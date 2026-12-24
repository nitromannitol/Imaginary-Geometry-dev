import Mathlib

/-!
The sheets of the two arguments along different banks of one component differ by a bounded amount.

`g` is holomorphic on the upper half plane with negative real part, `exp ∘ g` is injective, and at
two boundary points `g` continues holomorphically with purely imaginary boundary values (`Arc`).
Then the two boundary heights of `g` differ by less than `2π`, and the two boundary values of a
continuous argument of `g'` differ by at most `2π`.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.G19

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

/-- `g` continues across the boundary near `x` by `Φ`, with imaginary boundary values. -/
def Arc (g Φ : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ r > (0:ℝ), DifferentiableOn ℂ Φ (ball (x:ℂ) r) ∧ (∀ w ∈ ball (x:ℂ) r ∩ U, g w = Φ w) ∧
    (∀ t : ℝ, (t:ℂ) ∈ ball (x:ℂ) r → (Φ t).re = 0) ∧ 0 < (deriv Φ x).im

lemma isOpen_upper : IsOpen U := isOpen_lt continuous_const continuous_im

lemma convex_upper : Convex ℝ U := convex_halfSpace_im_gt 0

lemma neBot_upper (x : ℝ) : (𝓝[U] (x:ℂ)).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.1
  rw [Complex.closure_setOf_lt_im]
  simp

lemma exists_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsOpen S)
    (hc : Convex ℝ S) (hne : S.Nonempty) {f : E → ℂ} (hf : ContinuousOn f S)
    (h0 : ∀ x ∈ S, f x ≠ 0) :
    ∃ A : E → ℂ, ContinuousOn A S ∧ ∀ x ∈ S, exp (A x) = f x := by
  have : ContractibleSpace S := hc.contractibleSpace hne
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hne
  let F : C(S, ℂ) := ⟨S.restrict f, hf.restrict⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := ⟨a, ha⟩) (e₀ := log (f a)) (exp_log (h0 a ha)) (fun x => h0 x x.2)
  classical
  refine ⟨fun x => if h : x ∈ S then G ⟨x, h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine G.continuous.congr fun x => ?_
    show G x = if h : (x : E) ∈ S then G ⟨x, h⟩ else 0
    rw [dif_pos x.2]
  · intro x hx
    simp only [dif_pos hx]
    exact congrFun hG ⟨x, hx⟩

/-- Two continuous logarithms on a connected set differ by one multiple of `2πi`. -/
lemma log_unique {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    (hne : S.Nonempty) {A B : X → ℂ} (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (h : ∀ x ∈ S, exp (A x) = exp (B x)) :
    ∃ n : ℤ, ∀ x ∈ S, A x = B x + n * (2 * π * I) := by
  have hint : ∀ x ∈ S, ∃ n : ℤ, A x = B x + n * (2 * π * I) := fun x hx =>
    exp_eq_exp_iff_exists_int.1 (h x hx)
  set φ : X → ℝ := fun x => (A x - B x).im / (2 * π) with hφ
  have hφc : ContinuousOn φ S :=
    (continuous_im.comp_continuousOn (hA.sub hB)).div_const _
  have hval : ∀ x ∈ S, ∀ n : ℤ, A x = B x + n * (2 * π * I) → φ x = n := by
    intro x _ n hn
    simp only [hφ, hn, add_sub_cancel_left]
    simp
  have no : ∀ a ∈ S, ∀ b ∈ S, ∀ m n : ℤ, φ a = m → φ b = n → m < n → False := by
    intro a ha b hb m n hm hn hmn
    have hmn' : (m:ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨c, hc, hcv⟩ := hS.intermediate_value ha hb hφc
      (show (m:ℝ) + 1/2 ∈ Icc (φ a) (φ b) by rw [hm, hn]; constructor <;> linarith)
    obtain ⟨k, hk⟩ := hint c hc
    rw [hval c hc k hk] at hcv
    have h2 : (2:ℤ) * k = 2 * m + 1 := by
      have : (2:ℝ) * k = 2 * m + 1 := by rw [hcv]; ring
      exact_mod_cast this
    omega
  obtain ⟨a, ha⟩ := hne
  obtain ⟨m, hm⟩ := hint a ha
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hint x hx
  have : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · exact (no a ha x hx m n (hval a ha m hm) (hval x hx n hn) h1).elim
    · exact h1
    · exact (no x hx a ha n m (hval x hx n hn) (hval a ha m hm) h1).elim
  rw [this]; exact hn

/-- A continuous logarithm has a limit at a boundary pair where its exponential has a limit. -/
lemma joint_limit {F P : ℂ × ℂ → ℂ} (hF : ContinuousOn F (U ×ˢ U)) (hP : ContinuousOn P (U ×ˢ U))
    (he : ∀ p ∈ U ×ˢ U, exp (F p) = P p) {x y : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hlim : Tendsto P (𝓝[U ×ˢ U] ((x:ℂ), (y:ℂ))) (𝓝 c)) :
    ∃ Fs, Tendsto F (𝓝[U ×ˢ U] ((x:ℂ), (y:ℂ))) (𝓝 Fs) ∧ exp Fs = c := by
  have hq : Tendsto (fun p => P p / c) (𝓝[U ×ˢ U] ((x:ℂ), (y:ℂ))) (𝓝 1) := by
    simpa [div_self hc] using hlim.div_const c
  have hsl : ∀ᶠ p in 𝓝[U ×ˢ U] ((x:ℂ), (y:ℂ)), P p / c ∈ slitPlane :=
    hq.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhdsWithin_iff.1 hsl
  set D := (ball (x:ℂ) ε ∩ U) ×ˢ (ball (y:ℂ) ε ∩ U) with hD
  have hDU : D ⊆ U ×ˢ U := prod_mono inter_subset_right inter_subset_right
  have hDsl : ∀ p ∈ D, P p / c ∈ slitPlane := by
    intro p hp
    refine hε' ⟨?_, hDU hp⟩
    rw [← ball_prod_same]
    exact ⟨hp.1.1, hp.2.1⟩
  have hDc : Convex ℝ D :=
    ((convex_ball _ _).inter convex_upper).prod ((convex_ball _ _).inter convex_upper)
  have hDne : D.Nonempty := by
    have hm : ∀ t : ℝ, (t:ℂ) + (ε/2 : ℝ) * I ∈ ball (t:ℂ) ε ∩ U := by
      intro t
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · show 0 < ((t:ℂ) + (ε/2 : ℝ) * I).im
        simpa using hε
    exact ⟨(_, _), hm x, hm y⟩
  have hC : ContinuousOn (fun p => log (P p / c) + log c) D :=
    (((hP.mono hDU).div_const c).clog hDsl).add continuousOn_const
  obtain ⟨n, hn⟩ := log_unique hDc.isPreconnected hDne (hF.mono hDU) hC (by
    intro p hp
    have h0 : P p / c ≠ 0 := slitPlane_ne_zero (hDsl p hp)
    rw [he p (hDU hp), Complex.exp_add, exp_log h0, exp_log hc, div_mul_cancel₀ _ hc])
  refine ⟨log c + n * (2 * π * I), ?_, ?_⟩
  · have hev : ∀ᶠ p in 𝓝[U ×ˢ U] ((x:ℂ), (y:ℂ)),
        log (P p / c) + log c + n * (2 * π * I) = F p := by
      refine Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, fun p hp => ?_⟩
      have h1 := hp.1
      rw [← ball_prod_same] at h1
      exact (hn p ⟨⟨h1.1, hp.2.1⟩, ⟨h1.2, hp.2.2⟩⟩).symm
    refine Tendsto.congr' hev ?_
    have h2 := ((hq.clog one_mem_slitPlane).add_const (log c)).add_const (n * (2 * π * I))
    simpa using h2
  · rw [Complex.exp_add, exp_log hc, exp_int_mul_two_pi_mul_I, mul_one]

/-- One-sided limits of a continuous logarithm: one multiple of `2πi` serves every `w`. -/
lemma edge_limit {g : ℂ → ℂ} (hg : ContinuousOn g U) (hre : ∀ w ∈ U, (g w).re < 0)
    {y : ℝ} (hgy : Tendsto (fun z => (g z).re) (𝓝[U] (y:ℂ)) (𝓝 0))
    {F C : ℂ × ℂ → ℂ} {Cb : ℂ → ℂ} (hF : ContinuousOn F (U ×ˢ U))
    (hC : ContinuousOn C {p | p.1 ∈ U ∧ p.2 ∈ U ∧ (g p.1).re < (g p.2).re ∧ p.2.im < p.1.im})
    (he : ∀ p ∈ {p : ℂ × ℂ | p.1 ∈ U ∧ p.2 ∈ U ∧ (g p.1).re < (g p.2).re ∧ p.2.im < p.1.im},
      exp (C p) = exp (F p))
    (hlim : ∀ w ∈ U, Tendsto (fun z => C (w, z)) (𝓝[U] (y:ℂ)) (𝓝 (Cb w))) :
    ∃ n : ℤ, ∀ w ∈ U, Tendsto (fun z => F (w, z)) (𝓝[U] (y:ℂ)) (𝓝 (Cb w + n * (2 * π * I))) := by
  have := neBot_upper y
  have loc : ∀ w0 ∈ U, ∃ n : ℤ, ∀ᶠ w in 𝓝 w0, w ∈ U ∧
      Tendsto (fun z => F (w, z)) (𝓝[U] (y:ℂ)) (𝓝 (Cb w + n * (2 * π * I))) := by
    intro w0 hw0
    have hw0' : (0:ℝ) < w0.im := hw0
    set c := (g w0).re / 2 with hc
    have hc0 : c < 0 := by have := hre w0 hw0; simp only [hc]; linarith
    have h1 : ∀ᶠ w in 𝓝 w0, w ∈ U ∧ (g w).re < c ∧ w0.im / 2 < w.im := by
      refine (isOpen_upper.eventually_mem hw0).and (Filter.Eventually.and ?_ ?_)
      · have h2 : ContinuousAt (fun w => (g w).re) w0 :=
          continuous_re.continuousAt.comp (hg.continuousAt (isOpen_upper.mem_nhds hw0))
        exact h2.eventually_lt_const (by have := hre w0 hw0; simp only [hc]; linarith)
      · exact continuous_im.continuousAt.eventually_const_lt (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ z in 𝓝[U] (y:ℂ), c < (g z).re ∧ z.im < w0.im / 2 := by
      refine (hgy.eventually_const_lt hc0).and ?_
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      exact continuous_im.continuousAt.eventually_lt_const (by simpa using half_pos hw0')
    obtain ⟨s, hs, hs'⟩ := Metric.mem_nhdsWithin_iff.1 h3
    set D := ball w0 ρ ×ˢ (ball (y:ℂ) s ∩ U) with hD
    have hDsub : D ⊆ {p | p.1 ∈ U ∧ p.2 ∈ U ∧ (g p.1).re < (g p.2).re ∧ p.2.im < p.1.im} := by
      intro p hp
      have a := hρ' p.1 hp.1
      have b := hs' hp.2
      exact ⟨a.1, hp.2.2, a.2.1.trans b.1, b.2.trans a.2.2⟩
    have hDc : Convex ℝ D := (convex_ball _ _).prod ((convex_ball _ _).inter convex_upper)
    have hDne : D.Nonempty := by
      refine ⟨(w0, (y:ℂ) + (s/2 : ℝ) * I), mem_ball_self hρ, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · show 0 < ((y:ℂ) + (s/2 : ℝ) * I).im
        simpa using hs
    obtain ⟨n, hn⟩ := log_unique hDc.isPreconnected hDne
      (hF.mono (fun p hp => ⟨(hDsub hp).1, (hDsub hp).2.1⟩)) (hC.mono hDsub)
      (fun p hp => (he p (hDsub hp)).symm)
    refine ⟨n, ?_⟩
    filter_upwards [ball_mem_nhds w0 hρ] with w hw
    refine ⟨(hρ' w hw).1, ?_⟩
    have hev : ∀ᶠ z in 𝓝[U] (y:ℂ), C (w, z) + n * (2 * π * I) = F (w, z) := by
      refine Metric.mem_nhdsWithin_iff.2 ⟨s, hs, fun z hz => ?_⟩
      exact (hn (w, z) ⟨hw, hz⟩).symm
    exact Tendsto.congr' hev ((hlim w (hρ' w hw).1).add_const _)
  choose n hn using loc
  set m : U → ℤ := fun w => n w.1 w.2 with hm
  have hlc : IsLocallyConstant m := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w0
    have h := (hn w0.1 w0.2).eventually_nhds
    have h' : ∀ᶠ w : U in 𝓝 w0, ∀ᶠ v in 𝓝 (w:ℂ), v ∈ U ∧
        Tendsto (fun z => F (v, z)) (𝓝[U] (y:ℂ)) (𝓝 (Cb v + n w0.1 w0.2 * (2 * π * I))) :=
      continuous_subtype_val.continuousAt.eventually h
    filter_upwards [h'] with w hw
    have a := hw.self_of_nhds.2
    have b := (hn w.1 w.2).self_of_nhds.2
    have e := tendsto_nhds_unique b a
    have e' := add_left_cancel e
    have e'' := mul_right_cancel₀ two_pi_I_ne_zero e'
    exact_mod_cast e''
  have : PreconnectedSpace U := Subtype.preconnectedSpace convex_upper.isPreconnected
  have hI : (I:ℂ) ∈ U := by simp
  refine ⟨m ⟨I, hI⟩, fun w hw => ?_⟩
  rw [hlc.apply_eq_of_preconnectedSpace ⟨I, hI⟩ ⟨w, hw⟩]
  exact (hn w hw).self_of_nhds.2

/-- The joint limit is the limit of the one-sided limits. -/
lemma joint_eq_iterated {F : ℂ × ℂ → ℂ} {x y : ℝ} {Fs c : ℂ} {G : ℂ → ℂ}
    (hj : Tendsto F (𝓝[U ×ˢ U] ((x:ℂ), (y:ℂ))) (𝓝 Fs))
    (h1 : ∀ w ∈ U, Tendsto (fun z => F (w, z)) (𝓝[U] (y:ℂ)) (𝓝 (G w)))
    (h2 : Tendsto G (𝓝[U] (x:ℂ)) (𝓝 c)) : Fs = c := by
  have := neBot_upper x
  have := neBot_upper y
  have hG : Tendsto G (𝓝[U] (x:ℂ)) (𝓝 Fs) := by
    rw [(closed_nhds_basis Fs).tendsto_right_iff]
    rintro V ⟨hV, hVc⟩
    rw [nhdsWithin_prod_eq] at hj
    have h := (hj.eventually_mem hV).curry
    filter_upwards [h, self_mem_nhdsWithin] with w hw hwU
    exact hVc.mem_of_tendsto (h1 w hwU) hw
  exact tendsto_nhds_unique hG h2

lemma swap_limit {F : ℂ × ℂ → ℂ} {x y : ℝ} {Fs : ℂ}
    (hj : Tendsto F (𝓝[U ×ˢ U] ((x:ℂ), (y:ℂ))) (𝓝 Fs)) :
    Tendsto (fun p : ℂ × ℂ => F (p.2, p.1)) (𝓝[U ×ˢ U] ((y:ℂ), (x:ℂ))) (𝓝 Fs) := by
  refine hj.comp ?_
  refine ContinuousWithinAt.tendsto_nhdsWithin
    (f := fun p : ℂ × ℂ => (p.2, p.1)) (x := ((y:ℂ), (x:ℂ))) ?_ (fun p hp => ⟨hp.2, hp.1⟩)
  exact continuous_swap.continuousWithinAt

section
variable {g Φ Φx Φy : ℂ → ℂ} {x y : ℝ}

lemma Arc.re_at (h : Arc g Φ x) : (Φ x).re = 0 := by
  obtain ⟨r, hr, -, -, h3, -⟩ := h
  exact h3 x (mem_ball_self hr)

lemma Arc.val (h : Arc g Φ x) : Φ x = (Φ x).im * I := by
  apply Complex.ext <;> simp [h.re_at]

lemma Arc.tendsto (h : Arc g Φ x) : Tendsto g (𝓝[U] (x:ℂ)) (𝓝 ((Φ x).im * I)) := by
  rw [← h.val]
  obtain ⟨r, hr, h1, h2, -, -⟩ := h
  have hc : Tendsto Φ (𝓝[U] (x:ℂ)) (𝓝 (Φ x)) :=
    (h1.differentiableAt (ball_mem_nhds _ hr)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (x:ℂ) hr)] with w hwU hw
  exact (h2 w ⟨hw, hwU⟩).symm

lemma Arc.tendsto_re (h : Arc g Φ x) : Tendsto (fun z => (g z).re) (𝓝[U] (x:ℂ)) (𝓝 0) := by
  have := (continuous_re.tendsto _).comp h.tendsto
  simpa [Function.comp_def] using this

lemma Arc.deriv_re (h : Arc g Φ x) : (deriv Φ x).re = 0 := by
  obtain ⟨r, hr, h1, -, h3, -⟩ := h
  have hd : HasDerivAt Φ (deriv Φ x) (x:ℂ) :=
    (h1.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (Φ t).re) (deriv Φ x).re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
  have h4 : HasDerivAt (fun t : ℝ => (Φ t).re) 0 x := by
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    have : ∀ᶠ t : ℝ in 𝓝 x, (t:ℂ) ∈ ball (x:ℂ) r :=
      continuous_ofReal.continuousAt.eventually (ball_mem_nhds _ hr)
    filter_upwards [this] with t ht using h3 t ht
  exact h2.unique h4

/-- Different boundary points have different boundary values of `exp g`. -/
lemma exp_ne (hinj : InjOn (fun w => exp (g w)) U) (hre : ∀ w ∈ U, (g w).re < 0)
    (hx : Arc g Φx x) (hy : Arc g Φy y) (hxy : x ≠ y) : exp (Φx x) ≠ exp (Φy y) := by
  intro heq
  obtain ⟨rx, hrx, x1, x2, x3, x4⟩ := hx
  obtain ⟨ry, hry, y1, y2, -, -⟩ := hy
  have hd : 0 < |x - y| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hxy); linarith
  have hxa : AnalyticAt ℂ Φx x := x1.analyticAt (ball_mem_nhds _ hrx)
  have hsd : HasStrictDerivAt (fun w => exp (Φx w)) (exp (Φx x) * deriv Φx x) (x:ℂ) :=
    hxa.hasStrictDerivAt.cexp
  have hne : exp (Φx x) * deriv Φx x ≠ 0 := by
    refine mul_ne_zero (exp_ne_zero _) (fun h => ?_)
    rw [h] at x4; simp at x4
  have hmap := hsd.map_nhds_eq hne
  have hpos : ∀ᶠ w in 𝓝 (x:ℂ), 0 < (deriv Φx w).im :=
    (continuous_im.continuousAt.comp hxa.deriv.continuousAt).eventually_const_lt x4
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1
    (hpos.and (Filter.Eventually.and
      (show ∀ᶠ w in 𝓝 (x:ℂ), w ∈ ball (x:ℂ) rx from ball_mem_nhds _ hrx)
      (show ∀ᶠ w in 𝓝 (x:ℂ), w ∈ ball (x:ℂ) _ from ball_mem_nhds _ hd)))
  have himg : (fun w => exp (Φx w)) '' ball (x:ℂ) δ ∈ 𝓝 (exp (Φy y)) := by
    rw [← heq, ← hmap]
    exact image_mem_map (ball_mem_nhds _ hδ)
  have hcy : ContinuousAt (fun w => exp (Φy w)) (y:ℂ) :=
    (y1.differentiableAt (ball_mem_nhds _ hry)).continuousAt.cexp
  have hev : ∀ᶠ w in 𝓝[U] (y:ℂ), w ∈ U ∧ w ∈ ball (y:ℂ) ry ∧ w ∈ ball (y:ℂ) (|x-y|/2) ∧
      exp (Φy w) ∈ (fun w => exp (Φx w)) '' ball (x:ℂ) δ := by
    refine Filter.Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds ?_)
    exact Filter.Eventually.and (ball_mem_nhds _ hry)
      (Filter.Eventually.and (ball_mem_nhds _ hd) (hcy.eventually_mem himg))
  have := neBot_upper y
  obtain ⟨w2, w2U, w2r, w2d, w1, hw1, hw12⟩ := hev.exists
  have hg2 : g w2 = Φy w2 := y2 w2 ⟨w2r, w2U⟩
  have hre1 : (Φx w1).re < 0 := by
    have h1 : ‖exp (Φx w1)‖ < 1 := by
      simp only at hw12
      rw [hw12, norm_exp, Real.exp_lt_one_iff, ← hg2]
      exact hre w2 w2U
    rwa [norm_exp, Real.exp_lt_one_iff] at h1
  have hw1U : 0 < w1.im := by
    by_contra hle
    push Not at hle
    have hseg : ∀ s ∈ Icc w1.im 0, (w1.re : ℂ) + s * I ∈ ball (x:ℂ) δ := by
      intro s hs
      rw [mem_ball, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hw1
      refine lt_of_le_of_lt ?_ hw1
      rw [Complex.norm_def, Complex.norm_def]
      apply Real.sqrt_le_sqrt
      have h1 := hs.1
      have h2 := hs.2
      simp [normSq_apply]
      nlinarith
    have hder : ∀ s ∈ Icc w1.im 0, HasDerivAt (fun s : ℝ => (Φx (w1.re + s * I)).re)
        (-(deriv Φx (w1.re + s * I)).im) s := by
      intro s hs
      have hmem := hseg s hs
      have hdx : HasDerivAt Φx (deriv Φx (w1.re + s * I)) (w1.re + s * I) :=
        (x1.differentiableAt (isOpen_ball.mem_nhds (hδ' _ hmem).2.1)).hasDerivAt
      have hl : HasDerivAt (fun s : ℝ => (w1.re:ℂ) + s * I) I s := by
        simpa using (((hasDerivAt_id s).ofReal_comp).mul_const I).const_add (w1.re:ℂ)
      have h := reCLM.hasFDerivAt.comp_hasDerivAt s (hdx.comp s hl)
      simpa [Function.comp_def, mul_I_re] using h
    have hanti : AntitoneOn (fun s : ℝ => (Φx (w1.re + s * I)).re) (Icc w1.im 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hs' := interior_subset hs
      rw [(hder s hs').deriv]
      have := (hδ' _ (hseg s hs')).1
      linarith
    have h := hanti (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
    have h0 : (Φx (w1.re + (0:ℝ) * I)).re = 0 := by
      have : ((w1.re:ℂ)) ∈ ball (x:ℂ) rx := by
        have := (hδ' _ (hseg 0 (right_mem_Icc.2 hle))).2.1
        simpa using this
      simpa using x3 _ this
    have h1 : (w1.re:ℂ) + (w1.im:ℂ) * I = w1 := re_add_im w1
    simp only [h1] at h
    rw [h0] at h
    linarith
  have hg1 : g w1 = Φx w1 := x2 w1 ⟨(hδ' _ hw1).2.1, hw1U⟩
  have h12 : w1 = w2 := hinj hw1U w2U (by simp only [hg1, hg2]; exact hw12)
  have d1 := (hδ' _ hw1).2.2
  rw [mem_ball] at d1 w2d
  rw [h12] at d1
  have d3 : dist (x:ℂ) (y:ℂ) = |x - y| := by
    rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have := dist_triangle (x:ℂ) w2 (y:ℂ)
  rw [dist_comm (x:ℂ) w2, d3] at this
  linarith

lemma height_ne (hinj : InjOn (fun w => exp (g w)) U) (hre : ∀ w ∈ U, (g w).re < 0)
    (hx : Arc g Φx x) (hy : Arc g Φy y) (hxy : x ≠ y) (n : ℤ) :
    (Φx x).im - (Φy y).im ≠ n * (2 * π) := by
  intro h
  apply exp_ne hinj hre hx hy hxy
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  apply Complex.ext
  · simp [hx.re_at, hy.re_at]
  · simp; linarith

end

private lemma arg_ofReal_mul_I {t : ℝ} (ht : 0 < t) : (log ((t:ℂ) * I)).im = π / 2 := by
  rw [log_im, arg_real_mul _ ht, arg_I]

private lemma arg_ofReal_mul_I_neg {t : ℝ} (ht : t < 0) : (log ((t:ℂ) * I)).im = -(π / 2) := by
  have : (t:ℂ) * I = ((-t : ℝ) : ℂ) * -I := by push_cast; ring
  rw [this, log_im, arg_real_mul _ (neg_pos.2 ht), arg_neg_I]

set_option maxHeartbeats 1000000 in
/-- The two heights differ by less than `2π`. -/
theorem height_close {g Φx Φy : ℂ → ℂ} {x y : ℝ} (hg : DifferentiableOn ℂ g U)
    (hre : ∀ w ∈ U, (g w).re < 0) (hinj : InjOn (fun w => exp (g w)) U)
    (hx : Arc g Φx x) (hy : Arc g Φy y) : |(Φx x).im - (Φy y).im| < 2 * π := by
  have hgc := hg.continuousOn
  have hI : (I:ℂ) ∈ U := by simp
  set P : ℂ × ℂ → ℂ := fun p => g p.1 - g p.2 - 2 * π * I with hPdef
  have hP : ContinuousOn P (U ×ˢ U) :=
    ((hgc.comp continuousOn_fst (fun p hp => hp.1)).sub
      (hgc.comp continuousOn_snd (fun p hp => hp.2))).sub continuousOn_const
  have hP0 : ∀ p ∈ U ×ˢ U, P p ≠ 0 := by
    intro p hp h
    have h1 : g p.1 = g p.2 + 2 * π * I := by
      simp only [hPdef] at h; linear_combination h
    have h2 : p.1 = p.2 := hinj hp.1 hp.2 (by
      simp only [h1, Complex.exp_add, exp_two_pi_mul_I, mul_one])
    rw [h2] at h1
    exact two_pi_I_ne_zero (by linear_combination -h1)
  obtain ⟨A, hA, hAe⟩ := exists_log (isOpen_upper.prod isOpen_upper) (convex_upper.prod convex_upper)
    ⟨(I, I), hI, hI⟩ hP hP0
  have hAs : ContinuousOn (fun p : ℂ × ℂ => A (p.2, p.1)) (U ×ˢ U) :=
    hA.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
  have key : ∀ (z : ℝ) (Φ : ℂ → ℂ), Arc g Φ z → ∃ a b : ℤ,
      (∀ w ∈ U, Tendsto (fun v => A (w, v)) (𝓝[U] (z:ℂ))
        (𝓝 (log (-(g w - (Φ z).im * I - 2 * π * I)) + π * I + a * (2 * π * I)))) ∧
      (∀ w ∈ U, Tendsto (fun v => A (v, w)) (𝓝[U] (z:ℂ))
        (𝓝 (log ((Φ z).im * I - g w - 2 * π * I) + b * (2 * π * I)))) := by
    intro z Φ hz
    have gfst : ContinuousOn (fun p : ℂ × ℂ => g p.1)
        {p | p.1 ∈ U ∧ p.2 ∈ U ∧ (g p.1).re < (g p.2).re ∧ p.2.im < p.1.im} :=
      hgc.comp continuousOn_fst (fun p hp => hp.1)
    have gsnd : ContinuousOn (fun p : ℂ × ℂ => g p.2)
        {p | p.1 ∈ U ∧ p.2 ∈ U ∧ (g p.1).re < (g p.2).re ∧ p.2.im < p.1.im} :=
      hgc.comp continuousOn_snd (fun p hp => hp.2.1)
    obtain ⟨a, ha⟩ := edge_limit hgc hre hz.tendsto_re (F := A)
      (C := fun p => log (-(g p.1 - g p.2 - 2 * π * I)) + π * I)
      (Cb := fun w => log (-(g w - (Φ z).im * I - 2 * π * I)) + π * I) hA
      ((((gfst.sub gsnd).sub continuousOn_const).neg.clog (fun p hp => by
        refine Or.inl ?_
        have := hp.2.2.1
        simp
        linarith)).add continuousOn_const)
      (fun p hp => by
        have h0 : P p ≠ 0 := hP0 p ⟨hp.1, hp.2.1⟩
        rw [hAe p ⟨hp.1, hp.2.1⟩, Complex.exp_add, exp_log (by simpa [hPdef] using neg_ne_zero.2 h0),
          exp_pi_mul_I]
        simp only [hPdef]; ring)
      (fun w hw => by
        refine (Tendsto.clog ((( hz.tendsto.const_sub (g w)).sub_const _).neg) (Or.inl ?_)).add_const _
        have := hre w hw
        simp
        linarith)
    obtain ⟨b, hb⟩ := edge_limit hgc hre hz.tendsto_re (F := fun p => A (p.2, p.1))
      (C := fun p => log (g p.2 - g p.1 - 2 * π * I))
      (Cb := fun w => log ((Φ z).im * I - g w - 2 * π * I)) hAs
      (((gsnd.sub gfst).sub continuousOn_const).clog (fun p hp => by
        refine Or.inl ?_
        have := hp.2.2.1
        simp
        linarith))
      (fun p hp => by
        have h0 : P (p.2, p.1) ≠ 0 := hP0 _ ⟨hp.2.1, hp.1⟩
        rw [hAe (p.2, p.1) ⟨hp.2.1, hp.1⟩, exp_log (by simpa [hPdef] using h0)])
      (fun w hw => by
        refine Tendsto.clog ((hz.tendsto.sub_const (g w)).sub_const _) (Or.inl ?_)
        have := hre w hw
        simp
        linarith)
    exact ⟨a, b, fun w hw => by simpa using ha w hw, hb⟩
  have rel : ∀ (z z' : ℝ) (Φ Φ' : ℂ → ℂ), Arc g Φ z → Arc g Φ' z' →
      (Φ z).im - (Φ' z').im ≠ 2 * π → ∀ a b : ℤ,
      (∀ w ∈ U, Tendsto (fun v => A (w, v)) (𝓝[U] (z':ℂ))
        (𝓝 (log (-(g w - (Φ' z').im * I - 2 * π * I)) + π * I + a * (2 * π * I)))) →
      (∀ w ∈ U, Tendsto (fun v => A (v, w)) (𝓝[U] (z:ℂ))
        (𝓝 (log ((Φ z).im * I - g w - 2 * π * I) + b * (2 * π * I)))) →
      b - a = if (Φ z).im - (Φ' z').im < 2 * π then 1 else 0 := by
    intro z z' Φ Φ' hz hz' hne a b ha hb
    set d := (Φ z).im - (Φ' z').im - 2 * π with hd
    have hd0 : d ≠ 0 := sub_ne_zero.2 hne
    have hc : (d:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hd0) I_ne_zero
    have hPlim : Tendsto P (𝓝[U ×ˢ U] ((z:ℂ), (z':ℂ))) (𝓝 ((d:ℂ) * I)) := by
      rw [nhdsWithin_prod_eq]
      have h := ((hz.tendsto.comp tendsto_fst).sub
        (hz'.tendsto.comp (tendsto_snd (f := 𝓝[U] (z:ℂ))))).sub_const (2 * π * I)
      have e : (d:ℂ) * I = (Φ z).im * I - (Φ' z').im * I - 2 * π * I := by
        rw [hd]; push_cast; ring
      rw [e]; exact h
    obtain ⟨As, hAs1, -⟩ := joint_limit hA hP hAe hc hPlim
    have l1 : Tendsto (fun w => log (-(g w - (Φ' z').im * I - 2 * π * I)) + π * I + a * (2 * π * I))
        (𝓝[U] (z:ℂ)) (𝓝 (log (((-d : ℝ) : ℂ) * I) + π * I + a * (2 * π * I))) := by
      have e : (((-d : ℝ) : ℂ) * I) = -((Φ z).im * I - (Φ' z').im * I - 2 * π * I) := by
        rw [hd]; push_cast; ring
      rw [e]
      refine ((Tendsto.clog (((hz.tendsto.sub_const _).sub_const _).neg) ?_).add_const _).add_const _
      rw [← e]
      exact Or.inr (by simpa using hd0)
    have l2 : Tendsto (fun w => log ((Φ z).im * I - g w - 2 * π * I) + b * (2 * π * I))
        (𝓝[U] (z':ℂ)) (𝓝 (log ((d : ℂ) * I) + b * (2 * π * I))) := by
      have e : (d : ℂ) * I = (Φ z).im * I - (Φ' z').im * I - 2 * π * I := by
        rw [hd]; push_cast; ring
      rw [e]
      refine (Tendsto.clog ((hz'.tendsto.const_sub _).sub_const _) ?_).add_const _
      rw [← e]
      exact Or.inr (by simpa using hd0)
    have e1 := joint_eq_iterated hAs1 ha l1
    have e2 := joint_eq_iterated (swap_limit hAs1) hb l2
    have e := congrArg Complex.im (e1.symm.trans e2)
    have i1 : ((a:ℂ) * (2 * π * I)).im = a * (2 * π) := by simp
    have i2 : ((b:ℂ) * (2 * π * I)).im = b * (2 * π) := by simp
    have i3 : ((π:ℂ) * I).im = π := by simp
    rw [add_im, add_im, add_im, i1, i2, i3] at e
    have hpi := Real.pi_pos
    rcases lt_or_gt_of_ne hd0 with h | h
    · rw [arg_ofReal_mul_I (neg_pos.2 h), arg_ofReal_mul_I_neg h] at e
      rw [if_pos (by linarith)]
      have : (b:ℝ) - a = 1 := by
        have h2 : ((b:ℝ) - a - 1) * (2 * π) = 0 := by linear_combination -e
        rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
      exact_mod_cast this
    · rw [arg_ofReal_mul_I_neg (by linarith : -d < 0), arg_ofReal_mul_I h] at e
      rw [if_neg (by linarith)]
      have : (b:ℝ) - a = 0 := by
        have h2 : ((b:ℝ) - a) * (2 * π) = 0 := by linear_combination -e
        rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
      exact_mod_cast this
  have hpi := Real.pi_pos
  have same : ∀ (z : ℝ) (Φ : ℂ → ℂ), (Φ z).im - (Φ z).im ≠ 2 * π := by
    intro z Φ h; rw [sub_self] at h; linarith
  have ne2 : (Φx x).im - (Φy y).im ≠ 2 * π ∧ (Φy y).im - (Φx x).im ≠ 2 * π := by
    by_cases hxy : x = y
    · have e : (Φx x).im = (Φy y).im := by
        subst hxy
        have := neBot_upper x
        have h := tendsto_nhds_unique hx.tendsto hy.tendsto
        simpa using congrArg Complex.im h
      rw [e]; simp; exact hpi.ne
    · have h1 := height_ne hinj hre hx hy hxy 1
      have h2 := height_ne hinj hre hy hx (Ne.symm hxy) 1
      simp only [Int.cast_one, one_mul] at h1 h2
      exact ⟨h1, h2⟩
  obtain ⟨ax, bx, hax, hbx⟩ := key x Φx hx
  obtain ⟨ay, by', hay, hby⟩ := key y Φy hy
  have r1 := rel x y Φx Φy hx hy ne2.1 ay bx hay hbx
  have r2 := rel y x Φy Φx hy hx ne2.2 ax by' hax hby
  have r3 := rel x x Φx Φx hx hx (same x Φx) ax bx hax hbx
  have r4 := rel y y Φy Φy hy hy (same y Φy) ay by' hay hby
  rw [sub_self, if_pos (by linarith)] at r3 r4
  rw [abs_sub_lt_iff]
  by_contra hcon
  rw [not_and_or] at hcon
  rcases hcon with h | h
  · rw [if_neg h] at r1
    split_ifs at r2 <;> omega
  · rw [if_neg h] at r2
    split_ifs at r1 <;> omega

/-- The two sheets of a continuous logarithm of `g'` differ by at most one turn. -/
theorem sheet_close {g L Φx Φy : ℂ → ℂ} {x y : ℝ} (hg : DifferentiableOn ℂ g U)
    (hre : ∀ w ∈ U, (g w).re < 0) (hinj : InjOn (fun w => exp (g w)) U)
    (hL : ContinuousOn L U) (hLe : ∀ w ∈ U, exp (L w) = deriv g w)
    (hx : Arc g Φx x) (hy : Arc g Φy y) :
    ∃ lx ly : ℂ, Tendsto L (𝓝[U] (x:ℂ)) (𝓝 lx) ∧ Tendsto L (𝓝[U] (y:ℂ)) (𝓝 ly) ∧
      (∃ k : ℤ, lx.im = π / 2 + k * (2 * π)) ∧ (∃ k : ℤ, ly.im = π / 2 + k * (2 * π)) ∧
      |lx.im - ly.im| ≤ 2 * π := by
  have hgc := hg.continuousOn
  have hI : (I:ℂ) ∈ U := by simp
  have hpi := Real.pi_pos
  have hdc : ContinuousOn (deriv g) U := (hg.deriv isOpen_upper).continuousOn
  have hseg : ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0:ℝ) 1, b + (t:ℂ) * (a - b) ∈ U := by
    intro a ha b hb t ht
    have := convex_upper.add_smul_sub_mem hb ha ht
    simpa [real_smul] using this
  set q : ℂ × ℂ → ℂ := fun p => ∫ t in (0:ℝ)..1, deriv g (p.2 + (t:ℂ) * (p.1 - p.2)) with hq
  have hqc : ContinuousOn q (U ×ˢ U) := by
    rw [continuousOn_iff_continuous_restrict]
    set f : ↥(U ×ˢ U) → ℝ → ℂ := fun p t =>
      deriv g (p.1.2 + ((projIcc (0:ℝ) 1 zero_le_one t : ℝ) : ℂ) * (p.1.1 - p.1.2)) with hf
    have hfc : Continuous f.uncurry := by
      refine hdc.comp_continuous (by fun_prop) (fun a => ?_)
      exact hseg _ a.1.2.1 _ a.1.2.2 _ (projIcc (0:ℝ) 1 zero_le_one a.2).2
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hfc 0 1
    have e : (U ×ˢ U).restrict q = fun p => ∫ t in (0:ℝ)..1, f p t := by
      funext p
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le zero_le_one] at ht
      simp only [hf, projIcc_of_mem zero_le_one ht]
    exact h.congr fun p => (congrFun e p).symm
  have hqd : ∀ w, q (w, w) = deriv g w := by
    intro w; simp [hq]
  have hqs : ∀ a ∈ U, ∀ b ∈ U, (a - b) * q (a, b) = g a - g b := by
    intro a ha b hb
    have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => g (b + (t:ℂ) * (a - b)))
        ((a - b) * deriv g (b + (t:ℂ) * (a - b))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt g (deriv g (b + (t:ℂ) * (a - b))) (b + (t:ℂ) * (a - b)) :=
        (hg.differentiableAt (isOpen_upper.mem_nhds (hseg a ha b hb t ht))).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => b + (t:ℂ) * (a - b)) (a - b) t := by
        simpa using (((hasDerivAt_id t).ofReal_comp).mul_const (a - b)).const_add b
      simpa [Function.comp_def, mul_comm] using h1.comp t h2
    have hint : IntervalIntegrable (fun t : ℝ => (a - b) * deriv g (b + (t:ℂ) * (a - b)))
        MeasureTheory.volume 0 1 := by
      refine (continuousOn_const.mul (hdc.comp (by fun_prop) (fun t ht => ?_))).intervalIntegrable
      rw [uIcc_of_le zero_le_one] at ht
      exact hseg a ha b hb t ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_const_mul] at h
    simpa [hq] using h
  have hd0 : ∀ w ∈ U, deriv g w ≠ 0 := fun w hw => hLe w hw ▸ exp_ne_zero _
  have hq0 : ∀ p ∈ U ×ˢ U, q p ≠ 0 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ h
    by_cases hab : a = b
    · subst hab
      exact hd0 a ha (by rw [← hqd]; exact h)
    · have h1 := hqs a ha b hb
      rw [h, mul_zero] at h1
      have : g a = g b := by linear_combination -h1
      exact hab (hinj ha hb (by simp only [this]))
  obtain ⟨A, hA, hAe⟩ := exists_log (isOpen_upper.prod isOpen_upper) (convex_upper.prod convex_upper)
    ⟨(I, I), hI, hI⟩ hqc hq0
  have hAs : ContinuousOn (fun p : ℂ × ℂ => A (p.2, p.1)) (U ×ˢ U) :=
    hA.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
  obtain ⟨n, hn⟩ := log_unique convex_upper.isPreconnected ⟨I, hI⟩ hL
    (hA.comp (continuous_id.prodMk continuous_id).continuousOn (fun w hw => ⟨hw, hw⟩))
    (fun w hw => by
      rw [hLe w hw]
      exact ((hAe (w, w) ⟨hw, hw⟩).trans (hqd w)).symm)
  have key : ∀ (z : ℝ) (Φ : ℂ → ℂ), Arc g Φ z → ∃ a b : ℤ,
      (∀ w ∈ U, Tendsto (fun v => A (w, v)) (𝓝[U] (z:ℂ))
        (𝓝 (log (-(g w - (Φ z).im * I)) + π * I - (log (-I * (w - z)) + π / 2 * I)
          + a * (2 * π * I)))) ∧
      (∀ w ∈ U, Tendsto (fun v => A (v, w)) (𝓝[U] (z:ℂ))
        (𝓝 (log ((Φ z).im * I - g w) - (log (I * (z - w)) - π / 2 * I) + b * (2 * π * I)))) := by
    intro z Φ hz
    have gfst : ContinuousOn (fun p : ℂ × ℂ => g p.1)
        {p | p.1 ∈ U ∧ p.2 ∈ U ∧ (g p.1).re < (g p.2).re ∧ p.2.im < p.1.im} :=
      hgc.comp continuousOn_fst (fun p hp => hp.1)
    have gsnd : ContinuousOn (fun p : ℂ × ℂ => g p.2)
        {p | p.1 ∈ U ∧ p.2 ∈ U ∧ (g p.1).re < (g p.2).re ∧ p.2.im < p.1.im} :=
      hgc.comp continuousOn_snd (fun p hp => hp.2.1)
    have hz0 : Tendsto (fun v : ℂ => v) (𝓝[U] (z:ℂ)) (𝓝 (z:ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hne : ∀ p : ℂ × ℂ, p.2.im < p.1.im → p.1 - p.2 ≠ 0 := by
      intro p h h0
      rw [sub_eq_zero.1 h0] at h
      exact lt_irrefl _ h
    obtain ⟨a, ha⟩ := edge_limit hgc hre hz.tendsto_re (F := A)
      (C := fun p => log (-(g p.1 - g p.2)) + π * I - (log (-I * (p.1 - p.2)) + π / 2 * I))
      (Cb := fun w => log (-(g w - (Φ z).im * I)) + π * I - (log (-I * (w - z)) + π / 2 * I)) hA
      ((((gfst.sub gsnd).neg.clog (fun p hp => by
          refine Or.inl ?_
          have := hp.2.2.1
          simp
          linarith)).add continuousOn_const).sub
        ((ContinuousOn.clog (by fun_prop) (fun p hp => by
          refine Or.inl ?_
          have := hp.2.2.2
          simp
          linarith)).add continuousOn_const))
      (fun p hp => by
        have h1 : p.1 - p.2 ≠ 0 := hne p hp.2.2.2
        have h2 : -(g p.1 - g p.2) ≠ 0 := by
          intro h0
          have h3 : (g p.1).re = (g p.2).re := by
            have : g p.1 = g p.2 := by linear_combination -h0
            rw [this]
          exact hp.2.2.1.ne h3
        have h3 : -I * (p.1 - p.2) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) h1
        rw [hAe p ⟨hp.1, hp.2.1⟩, Complex.exp_sub, Complex.exp_add, Complex.exp_add, exp_log h2,
          exp_log h3, exp_pi_mul_I, show (π:ℂ) / 2 * I = π / 2 * I from rfl, exp_pi_div_two_mul_I]
        have h4 := hqs p.1 hp.1 p.2 hp.2.1
        have h5 : q p = (g p.1 - g p.2) / (p.1 - p.2) := by
          rw [eq_div_iff h1, mul_comm]; exact h4
        rw [h5]
        field_simp
        rw [I_sq]
        ring)
      (fun w hw => by
        have hw' : (0:ℝ) < w.im := hw
        refine Tendsto.sub ((Tendsto.clog (hz.tendsto.const_sub (g w)).neg (Or.inl ?_)).add_const _)
          ((Tendsto.clog ((hz0.const_sub w).const_mul (-I)) (Or.inl ?_)).add_const _)
        · have := hre w hw
          simp
          linarith
        · simpa using hw')
    obtain ⟨b, hb⟩ := edge_limit hgc hre hz.tendsto_re (F := fun p => A (p.2, p.1))
      (C := fun p => log (g p.2 - g p.1) - (log (I * (p.2 - p.1)) - π / 2 * I))
      (Cb := fun w => log ((Φ z).im * I - g w) - (log (I * (z - w)) - π / 2 * I)) hAs
      (((gsnd.sub gfst).clog (fun p hp => by
          refine Or.inl ?_
          have := hp.2.2.1
          simp
          linarith)).sub
        ((ContinuousOn.clog (by fun_prop) (fun p hp => by
          refine Or.inl ?_
          have := hp.2.2.2
          simp
          linarith)).sub continuousOn_const))
      (fun p hp => by
        have h1 : p.2 - p.1 ≠ 0 := by
          rw [← neg_sub]; exact neg_ne_zero.2 (hne p hp.2.2.2)
        have h2 : g p.2 - g p.1 ≠ 0 := by
          intro h0
          exact hp.2.2.1.ne (by rw [sub_eq_zero.1 h0])
        have h3 : I * (p.2 - p.1) ≠ 0 := mul_ne_zero I_ne_zero h1
        rw [hAe (p.2, p.1) ⟨hp.2.1, hp.1⟩, Complex.exp_sub, Complex.exp_sub, exp_log h2,
          exp_log h3, exp_pi_div_two_mul_I]
        have h4 := hqs p.2 hp.2.1 p.1 hp.1
        have h5 : q (p.2, p.1) = (g p.2 - g p.1) / (p.2 - p.1) := by
          rw [eq_div_iff h1, mul_comm]; exact h4
        rw [h5]
        field_simp)
      (fun w hw => by
        have hw' : (0:ℝ) < w.im := hw
        refine Tendsto.sub (Tendsto.clog (hz.tendsto.sub_const (g w)) (Or.inl ?_))
          ((Tendsto.clog ((hz0.sub_const w).const_mul I) (Or.inl ?_)).sub_const _)
        · have := hre w hw
          simp
          linarith
        · simpa using hw')
    exact ⟨a, b, fun w hw => by simpa using ha w hw, hb⟩
  -- the diagonal: both constants at `z` are the sheet of `g'` there
  have diag : ∀ (z : ℝ) (Φ : ℂ → ℂ), Arc g Φ z → ∀ a b : ℤ,
      (∀ w ∈ U, Tendsto (fun v => A (w, v)) (𝓝[U] (z:ℂ))
        (𝓝 (log (-(g w - (Φ z).im * I)) + π * I - (log (-I * (w - z)) + π / 2 * I)
          + a * (2 * π * I)))) →
      (∀ w ∈ U, Tendsto (fun v => A (v, w)) (𝓝[U] (z:ℂ))
        (𝓝 (log ((Φ z).im * I - g w) - (log (I * (z - w)) - π / 2 * I) + b * (2 * π * I)))) →
      b = a ∧ ∃ l : ℂ, Tendsto L (𝓝[U] (z:ℂ)) (𝓝 l) ∧ l.im = π / 2 + (a + n : ℤ) * (2 * π) := by
    intro z Φ hz a b ha hb
    have hre' := hz.deriv_re
    obtain ⟨r, hr, z1, z2, z3, z4⟩ := hz
    have hz' : Arc g Φ z := ⟨r, hr, z1, z2, z3, z4⟩
    set t' := (deriv Φ z).im with ht'
    have hder : deriv Φ z = t' * I := by
      apply Complex.ext <;> simp [hre', ht']
    have hΦa : AnalyticAt ℂ Φ z := z1.analyticAt (ball_mem_nhds _ hr)
    have hqlim : Tendsto q (𝓝[U ×ˢ U] ((z:ℂ), (z:ℂ))) (𝓝 (deriv Φ z)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have h1 := Metric.continuousAt_iff.1 hΦa.deriv.continuousAt (ε/2) (half_pos hε)
      obtain ⟨δ, hδ, hδ'⟩ := h1
      refine ⟨min δ r, lt_min hδ hr, fun p hp hpd => ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hpd
      have hbound : ∀ t ∈ uIoc (0:ℝ) 1,
          ‖deriv g (p.2 + (t:ℂ) * (p.1 - p.2)) - deriv Φ z‖ ≤ ε/2 := by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have hm : p.2 + (t:ℂ) * (p.1 - p.2) ∈ ball (z:ℂ) (min δ r) := by
          have h1 : p.1 ∈ ball (z:ℂ) (min δ r) := hpd.1
          have h2 : p.2 ∈ ball (z:ℂ) (min δ r) := hpd.2
          have := (convex_ball (z:ℂ) (min δ r)).add_smul_sub_mem h2 h1 htI
          simpa [real_smul] using this
        have hmU := hseg _ hp.1 _ hp.2 t htI
        have hmr : p.2 + (t:ℂ) * (p.1 - p.2) ∈ ball (z:ℂ) r :=
          ball_subset_ball (min_le_right _ _) hm
        have e : deriv g (p.2 + (t:ℂ) * (p.1 - p.2)) = deriv Φ (p.2 + (t:ℂ) * (p.1 - p.2)) := by
          apply Filter.EventuallyEq.deriv_eq
          filter_upwards [(isOpen_ball.inter isOpen_upper).mem_nhds ⟨hmr, hmU⟩] with w hw
          exact z2 w hw
        rw [e, ← dist_eq_norm]
        exact (hδ' (lt_of_lt_of_le hm (min_le_left _ _))).le
      have hint : IntervalIntegrable (fun t : ℝ => deriv g (p.2 + (t:ℂ) * (p.1 - p.2)))
          MeasureTheory.volume 0 1 := by
        refine (hdc.comp (by fun_prop) (fun t ht => ?_)).intervalIntegrable
        rw [uIcc_of_le zero_le_one] at ht
        exact hseg _ hp.1 _ hp.2 t ht
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const] at h2
      simp only [sub_zero, one_smul, abs_one, mul_one] at h2
      rw [dist_eq_norm]
      exact lt_of_le_of_lt h2 (half_lt_self hε)
    have hc : deriv Φ z ≠ 0 := by
      rw [hder]; exact mul_ne_zero (by exact_mod_cast z4.ne') I_ne_zero
    obtain ⟨As, hAs1, hAse⟩ := joint_limit hA hqc hAe hc hqlim
    -- the slope of `g` at `z`
    set s : ℂ → ℂ := fun w => (g w - (Φ z).im * I) / (I * (w - z)) with hs
    have hslim : Tendsto s (𝓝[U] (z:ℂ)) (𝓝 (t':ℂ)) := by
      have hd : HasDerivAt Φ (deriv Φ z) (z:ℂ) :=
        (z1.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
      have h1 := hasDerivAt_iff_tendsto_slope.1 hd
      have h2 : Tendsto (slope Φ z) (𝓝[U] (z:ℂ)) (𝓝 (deriv Φ z)) := by
        refine h1.mono_left (nhdsWithin_mono _ (fun w hw => ?_))
        intro h0
        have hw' : (0:ℝ) < w.im := hw
        rw [mem_singleton_iff.1 h0] at hw'
        simp at hw'
      have h3 := h2.div_const I
      rw [hder, mul_div_cancel_right₀ _ I_ne_zero] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (z:ℂ) hr)]
        with w hwU hw
      have hΦz : Φ z = (Φ z).im * I := hz'.val
      simp only [hs, slope_def_field]
      rw [z2 w ⟨hw, hwU⟩, ← hΦz, div_div, mul_comm (w - z) I]
    have hsl : (t':ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 z4
    have hlogs : ∀ᶠ w in 𝓝[U] (z:ℂ), ∀ u : ℂ, u = -I * (w - z) →
        log (-(g w - (Φ z).im * I)) = log u + log (s w) := by
      have harg : Tendsto (fun w => arg (s w)) (𝓝[U] (z:ℂ)) (𝓝 0) := by
        have h := (continuousAt_arg hsl).tendsto.comp hslim
        rwa [arg_ofReal_of_nonneg z4.le] at h
      have h1 : ∀ᶠ w in 𝓝[U] (z:ℂ), |arg (s w)| < π / 2 := by
        have := harg.abs
        rw [abs_zero] at this
        exact this.eventually_lt_const (half_pos hpi)
      have h2 : ∀ᶠ w in 𝓝[U] (z:ℂ), s w ≠ 0 :=
        hslim.eventually_ne (by exact_mod_cast z4.ne')
      filter_upwards [h1, h2, self_mem_nhdsWithin] with w h1 h2 hwU u hu
      have hw' : (0:ℝ) < w.im := hwU
      have hwz : w - (z:ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this
        linarith
      have hu0 : u ≠ 0 := by
        rw [hu]; exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) hwz
      have hure : 0 < u.re := by rw [hu]; simpa using hw'
      have hau : |arg u| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hure)
      have e : -(g w - (Φ z).im * I) = u * s w := by
        rw [hu]; simp only [hs]
        field_simp
      rw [e, log_mul hu0 h2]
      rw [abs_lt] at h1 hau
      constructor <;> linarith [h1.1, h1.2, hau.1, hau.2]
    have l1 : Tendsto (fun w => log (-(g w - (Φ z).im * I)) + π * I
          - (log (-I * (w - z)) + π / 2 * I) + a * (2 * π * I))
        (𝓝[U] (z:ℂ)) (𝓝 (log (t':ℂ) + π / 2 * I + a * (2 * π * I))) := by
      refine (((hslim.clog hsl).add_const _).add_const _).congr' ?_
      filter_upwards [hlogs] with w hw
      rw [hw _ rfl]; ring
    have l2 : Tendsto (fun w => log ((Φ z).im * I - g w) - (log (I * (z - w)) - π / 2 * I)
          + b * (2 * π * I))
        (𝓝[U] (z:ℂ)) (𝓝 (log (t':ℂ) + π / 2 * I + b * (2 * π * I))) := by
      refine (((hslim.clog hsl).add_const _).add_const _).congr' ?_
      filter_upwards [hlogs] with w hw
      have e1 : (Φ z).im * I - g w = -(g w - (Φ z).im * I) := by ring
      have e2 : I * ((z:ℂ) - w) = -I * (w - z) := by ring
      rw [e1, e2, hw _ rfl]; ring
    have e1 := joint_eq_iterated hAs1 ha l1
    have e2 := joint_eq_iterated (swap_limit hAs1) hb l2
    have hab : b = a := by
      have e := add_left_cancel (e2.symm.trans e1)
      have e' := mul_right_cancel₀ two_pi_I_ne_zero e
      exact_mod_cast e'
    refine ⟨hab, As + n * (2 * π * I), ?_, ?_⟩
    · have hd : Tendsto (fun w : ℂ => A (w, w)) (𝓝[U] (z:ℂ)) (𝓝 As) := by
        refine hAs1.comp ?_
        refine ContinuousWithinAt.tendsto_nhdsWithin
          (f := fun w : ℂ => (w, w)) (x := (z:ℂ)) ?_ (fun w hw => ⟨hw, hw⟩)
        exact (continuous_id.prodMk continuous_id).continuousWithinAt
      refine (hd.add_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hn w hw).symm
    · rw [e1]
      have h0 : (log (t':ℂ)).im = 0 := by rw [log_im, arg_ofReal_of_nonneg z4.le]
      have i1 : ∀ k : ℤ, ((k:ℂ) * (2 * π * I)).im = k * (2 * π) := by intro k; simp
      have i2 : ((π:ℂ) / 2 * I).im = π / 2 := by simp
      rw [add_im, add_im, add_im, h0, i1, i1, i2]
      push_cast
      ring
  -- two different points
  have off : ∀ (z z' : ℝ) (Φ Φ' : ℂ → ℂ), Arc g Φ z → Arc g Φ' z' → z < z' → ∀ a b : ℤ,
      (∀ w ∈ U, Tendsto (fun v => A (w, v)) (𝓝[U] (z':ℂ))
        (𝓝 (log (-(g w - (Φ' z').im * I)) + π * I - (log (-I * (w - z')) + π / 2 * I)
          + a * (2 * π * I)))) →
      (∀ w ∈ U, Tendsto (fun v => A (v, w)) (𝓝[U] (z:ℂ))
        (𝓝 (log ((Φ z).im * I - g w) - (log (I * (z - w)) - π / 2 * I) + b * (2 * π * I)))) →
      a - b = 0 ∨ a - b = 1 := by
    intro z z' Φ Φ' hz hz' hlt a b ha hb
    set d := (Φ z).im - (Φ' z').im with hd
    have hd0 : d ≠ 0 := by
      have := height_ne hinj hre hz hz' hlt.ne 0
      simpa [hd] using this
    have hzz : (z:ℂ) - (z':ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hlt.ne
    set c : ℂ := (d:ℂ) * I / ((z:ℂ) - z') with hcdef
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (by exact_mod_cast hd0) I_ne_zero) hzz
    have hqlim : Tendsto q (𝓝[U ×ˢ U] ((z:ℂ), (z':ℂ))) (𝓝 c) := by
      have h1 : Tendsto (fun p : ℂ × ℂ => (g p.1 - g p.2) / (p.1 - p.2))
          (𝓝[U ×ˢ U] ((z:ℂ), (z':ℂ))) (𝓝 c) := by
        have e : (d:ℂ) * I = (Φ z).im * I - (Φ' z').im * I := by rw [hd]; push_cast; ring
        rw [hcdef, e]
        refine Tendsto.div ?_ ?_ hzz
        · rw [nhdsWithin_prod_eq]
          exact (hz.tendsto.comp tendsto_fst).sub
            (hz'.tendsto.comp (tendsto_snd (f := 𝓝[U] (z:ℂ))))
        · exact ((continuous_fst.sub continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      have h2 : ∀ᶠ p in 𝓝[U ×ˢ U] ((z:ℂ), (z':ℂ)), p.1 - p.2 ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds
          (((continuous_fst.sub continuous_snd).tendsto _).eventually_ne hzz)
      filter_upwards [h2, self_mem_nhdsWithin] with p hp hpU
      rw [div_eq_iff hp, mul_comm]
      exact (hqs _ hpU.1 _ hpU.2).symm
    obtain ⟨As, hAs1, -⟩ := joint_limit hA hqc hAe hc hqlim
    have hw0 : Tendsto (fun v : ℂ => v) (𝓝[U] (z:ℂ)) (𝓝 (z:ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hw0' : Tendsto (fun v : ℂ => v) (𝓝[U] (z':ℂ)) (𝓝 (z':ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpos : 0 < z' - z := sub_pos.2 hlt
    have u1 : -I * ((z:ℂ) - z') = ((z' - z : ℝ) : ℂ) * I := by push_cast; ring
    have u2 : I * ((z:ℂ) - z') = ((z - z' : ℝ) : ℂ) * I := by push_cast; ring
    have l1 : Tendsto (fun w => log (-(g w - (Φ' z').im * I)) + π * I
          - (log (-I * (w - z')) + π / 2 * I) + a * (2 * π * I))
        (𝓝[U] (z:ℂ)) (𝓝 (log (((-d : ℝ) : ℂ) * I) + π * I
          - (log (((z' - z : ℝ) : ℂ) * I) + π / 2 * I) + a * (2 * π * I))) := by
      have e : (((-d : ℝ) : ℂ) * I) = -((Φ z).im * I - (Φ' z').im * I) := by
        rw [hd]; push_cast; ring
      refine (((Tendsto.clog (hz.tendsto.sub_const _).neg ?_).add_const _).sub
        ((Tendsto.clog ((hw0.sub_const _).const_mul (-I)) ?_).add_const _) |>.add_const _ |>.trans ?_)
      · rw [← e]; exact Or.inr (by simpa using hd0)
      · rw [u1]; exact Or.inr (by simpa using hpos.ne')
      · rw [← e, u1]
    have l2 : Tendsto (fun w => log ((Φ z).im * I - g w) - (log (I * (z - w)) - π / 2 * I)
          + b * (2 * π * I))
        (𝓝[U] (z':ℂ)) (𝓝 (log ((d:ℂ) * I) - (log (((z - z' : ℝ) : ℂ) * I) - π / 2 * I)
          + b * (2 * π * I))) := by
      have e : (d:ℂ) * I = (Φ z).im * I - (Φ' z').im * I := by rw [hd]; push_cast; ring
      refine ((Tendsto.clog (hz'.tendsto.const_sub _) ?_).sub
        ((Tendsto.clog ((hw0'.const_sub _).const_mul I) ?_).sub_const _) |>.add_const _ |>.trans ?_)
      · rw [← e]; exact Or.inr (by simpa using hd0)
      · rw [u2]; exact Or.inr (by simpa using (sub_neg.2 hlt).ne)
      · rw [← e, u2]
    have e1 := joint_eq_iterated hAs1 ha l1
    have e2 := joint_eq_iterated (swap_limit hAs1) hb l2
    have e := congrArg Complex.im (e1.symm.trans e2)
    have i1 : ∀ k : ℤ, ((k:ℂ) * (2 * π * I)).im = k * (2 * π) := by intro k; simp
    have i2 : ((π:ℂ) / 2 * I).im = π / 2 := by simp
    have i3 : ((π:ℂ) * I).im = π := by simp
    simp only [add_im, sub_im, i1, i2, i3] at e
    rw [arg_ofReal_mul_I hpos, arg_ofReal_mul_I_neg (sub_neg.2 hlt)] at e
    rcases lt_or_gt_of_ne hd0 with h | h
    · rw [arg_ofReal_mul_I (neg_pos.2 h), arg_ofReal_mul_I_neg h] at e
      left
      have : (a:ℝ) - b = 0 := by
        have h2 : ((a:ℝ) - b) * (2 * π) = 0 := by linear_combination e
        rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
      exact_mod_cast this
    · rw [arg_ofReal_mul_I_neg (by linarith : -d < 0), arg_ofReal_mul_I h] at e
      right
      have : (a:ℝ) - b = 1 := by
        have h2 : ((a:ℝ) - b - 1) * (2 * π) = 0 := by linear_combination e
        rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
      exact_mod_cast this
  obtain ⟨ax, bx, hax, hbx⟩ := key x Φx hx
  obtain ⟨ay, by', hay, hby⟩ := key y Φy hy
  obtain ⟨dx, lx, hlx, ix⟩ := diag x Φx hx ax bx hax hbx
  obtain ⟨dy, ly, hly, iy⟩ := diag y Φy hy ay by' hay hby
  refine ⟨lx, ly, hlx, hly, ⟨_, ix⟩, ⟨_, iy⟩, ?_⟩
  have hk : ax - ay = 0 ∨ ax - ay = 1 ∨ ax - ay = -1 := by
    rcases lt_trichotomy x y with h | h | h
    · have := off x y Φx Φy hx hy h ay bx hay hbx
      rw [dx] at this
      omega
    · subst h
      have := neBot_upper x
      have e := tendsto_nhds_unique hlx hly
      have e' := ix.symm.trans ((congrArg Complex.im e).trans iy)
      have e'' : ((ax + n : ℤ) : ℝ) = ((ay + n : ℤ) : ℝ) :=
        mul_right_cancel₀ (by positivity : (2:ℝ) * π ≠ 0) (add_left_cancel e')
      have : ax + n = ay + n := by exact_mod_cast e''
      omega
    · have := off y x Φy Φx hy hx h ax by' hax hby
      rw [dy] at this
      omega
  have e : lx.im - ly.im = ((ax - ay : ℤ) : ℝ) * (2 * π) := by
    rw [ix, iy]; push_cast; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  have h1 : |((ax - ay : ℤ) : ℝ)| ≤ 1 := by
    rcases hk with h | h | h <;> rw [h] <;> norm_num
  calc |((ax - ay : ℤ) : ℝ)| * (2 * π) ≤ 1 * (2 * π) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * π := one_mul _

end IGBlueprint.Lib.G19
