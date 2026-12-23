import IGBlueprint.Lib.N77_2FinCuts
import IGBlueprint.Lib.N29_11FinLine

/-!
# Node 78.2: the chamber which reaches the far edge

Two proper lines `β ≤ γ` cross the strip `0 < re < m` and end in horizontal rays at the heights
`h0 < h1`.  A chamber is a component of the strip cut by both lines which has a disk model.

* `Pocket.unique`: at most one chamber between the two lines reaches the far edge.
* `Pocket.no_later`: if the closure of that chamber contains a common point of the two lines, then
  the two lines have no later common point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

/-- A proper line which ends in the horizontal ray at height `h` beyond `re = m`. -/
structure Bank (m h : ℝ) (β : ℝ → ℂ) : Prop where
  line : ProperLine β
  far : ∀ z : ℂ, m ≤ z.re → (z ∈ range β ↔ z.im = h)
  bdd : ∃ M : ℝ, ∀ t, (β t).im < M ∧ -M < (β t).im

structure Pocket (m h0 h1 : ℝ) (β γ : ℝ → ℂ) (U : Set Sph) : Prop where
  strip : U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m}
  comp : ∀ W : Set ℂ, IsPreconnected W → W ⊆ {z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ) →
    (pt '' W ∩ U).Nonempty → pt '' W ⊆ U
  free : ∀ z : ℂ, pt z ∈ U → z ∉ range β ∧ z ∉ range γ
  model : ∃ k : ℂ → Sph, ContinuousOn k (closedBall 0 1) ∧ InjOn k (closedBall 0 1) ∧
    k '' ball 0 1 = U
  heights : ∀ z : ℂ, z.re = m → pt z ∈ closure U → z.im ∈ Icc h0 h1
  reaches : ∃ z : ℂ, z.re = m ∧ pt z ∈ closure U

theorem closed_range {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hU, hD, -, hcov, -⟩ := hf.sides
  have e : range f = (upSet f ∪ downSet f)ᶜ := by rw [hcov, compl_compl]
  rw [e]
  exact (hU.union hD).isClosed_compl

theorem embedding {f : ℝ → ℂ} (hf : ProperLine f) : IsEmbedding f := by
  have h1 : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded, tendsto_sup]
    refine ⟨?_, ?_⟩
    · exact tendsto_atTop_mono (fun t => (neg_le_abs _).trans (abs_re_le_norm (f t)))
        (tendsto_neg_atBot_atTop.comp hf.lo)
    · exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (abs_re_le_norm (f t))) hf.hi
  have h2 : IsProperMap f := isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, h1⟩
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hf.cont hf.inj
    h2.isClosedMap).isEmbedding

theorem mem_up {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} {M : ℝ} (hM : ∀ t, (f t).im < M)
    (hv : ∀ ζ : ℂ, ζ.re = z.re → z.im ≤ ζ.im → ζ ∉ range f) : z ∈ upSet f := by
  obtain ⟨-, -, -, -, -, -, ⟨Y, hY⟩, -⟩ := hf.sides
  refine (?_ : ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range f)ᶜ (y * I))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop z.im] with y hy hyz
  set V : Set ℂ := {ζ | ζ.re = z.re ∧ z.im ≤ ζ.im} with hV
  set H : Set ℂ := {ζ | M ≤ ζ.im} with hH
  have cV : Convex ℝ V :=
    (convex_hyperplane reLm.isLinear z.re).inter (convex_halfSpace_im_ge z.im)
  have cH : Convex ℝ H := convex_halfSpace_im_ge M
  have h1 : IsPreconnected (V ∪ H) := by
    refine IsPreconnected.union' ⟨(z.re : ℂ) + max M z.im * I, ?_⟩ cV.isPreconnected
      cH.isPreconnected
    refine ⟨⟨by simp, by simp⟩, by simp [hH]⟩
  have h2 : V ∪ H ⊆ (range f)ᶜ := by
    rintro ζ (h | h)
    · exact hv ζ h.1 h.2
    · rintro ⟨t, rfl⟩
      exact absurd (hM t) (not_lt.2 h)
  exact h1.subset_connectedComponentIn (Or.inr (by simpa [hH] using hy)) h2
    (Or.inl ⟨rfl, le_rfl⟩)

/-- Right of `re = m`, above every point of the line. -/
theorem mem_up_far {f : ℝ → ℂ} (hf : ProperLine f) {m h : ℝ} {M : ℝ} (hM : ∀ t, (f t).im < M)
    (hfar : ∀ ζ ∈ range f, m ≤ ζ.re → ζ.im ≤ h) {z : ℂ} (hz : m ≤ z.re) (hy : h < z.im) :
    z ∈ upSet f :=
  mem_up hf hM fun ζ e1 e2 hζ => absurd (hfar ζ hζ (e1 ▸ hz)) (not_le.2 (hy.trans_le e2))

section Pocket

variable {m h0 h1 : ℝ} {β γ : ℝ → ℂ} {U U' : Set Sph}

theorem preconnected_model (P : Pocket m h0 h1 β γ U) : IsPreconnected U := by
  obtain ⟨k, kc, -, rfl⟩ := P.model
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (kc.mono ball_subset_closedBall)

theorem closure_model {k : ℂ → Sph} (kc : ContinuousOn k (closedBall 0 1))
    (e : k '' ball 0 1 = U) : closure U ⊆ k '' closedBall 0 1 := by
  refine closure_minimal ?_ ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn kc).isClosed
  rw [← e]
  exact image_mono ball_subset_closedBall

theorem image_closed_sub {k : ℂ → Sph} (kc : ContinuousOn k (closedBall 0 1))
    (e : k '' ball 0 1 = U) : k '' closedBall 0 1 ⊆ closure U := by
  have hc : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← e, ← hc]
  exact (hc ▸ kc).image_closure

theorem re_le (P : Pocket m h0 h1 β γ U) {z : ℂ} (hz : pt z ∈ closure U) : z.re ∈ Icc 0 m := by
  have h1 : pt z ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := closure_mono P.strip hz
  have h2 : z ∈ closure {z : ℂ | z.re ∈ Ioo 0 m} := by
    have e : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e.closure_eq_preimage_closure_image]
    exact h1
  have h3 : closure {z : ℂ | z.re ∈ Ioo 0 m} ⊆ {z : ℂ | z.re ∈ Icc 0 m} :=
    closure_minimal (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage continuous_re)
  exact h3 h2

/-- A boundary point off both lines and inside the strip is not a point of the closure. -/
theorem mem_of_closure (P : Pocket m h0 h1 β γ U) (lb : ProperLine β) (lg : ProperLine γ) {z : ℂ}
    (hz : pt z ∈ closure U) (hs : z.re ∈ Ioo 0 m) (nb : z ∉ range β) (ng : z ∉ range γ) :
    pt z ∈ U := by
  have ho : IsOpen ({z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ)) :=
    (isOpen_Ioo.preimage continuous_re).sdiff ((closed_range lb).union (closed_range lg))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho z ⟨hs, fun h => h.elim nb ng⟩
  have hn : pt '' ball z r ∈ 𝓝 (pt z) :=
    (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨z, mem_ball_self hr, rfl⟩
  have h := P.comp _ (convex_ball z r).isPreconnected hb (mem_closure_iff_nhds.1 hz _ hn)
  exact h ⟨z, mem_ball_self hr, rfl⟩

/-- A corner of the far edge is not the only point of the far edge in the closure. -/
theorem interior_height (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1)
    (lb : ProperLine β) (lg : ProperLine γ) {lam mu : ℝ → ℂ} {hl hmu : ℝ}
    (L : Bank m hl lam) (M : Bank m hmu mu) (ne : hl ≠ hmu) (hcl : hl = h0 ∨ hl = h1)
    (hsplit : range β ∪ range γ = range lam ∪ range mu) {z : ℂ} (zm : z.re = m) (zh : z.im = hl)
    (hz : pt z ∈ closure U) : ∃ w : ℂ, w.re = m ∧ w.im ∈ Ioo h0 h1 ∧ pt w ∈ closure U := by
  by_contra hno
  obtain ⟨k, kc, ki, ke⟩ := P.model
  obtain ⟨x0, hx0, e0⟩ := closure_model kc ke hz
  have zU : pt z ∉ U := fun h => by
    obtain ⟨w, hw, e⟩ := P.strip h
    have : w = z := OnePoint.coe_injective e
    exact absurd (this ▸ hw.2) (by rw [zm]; exact lt_irrefl _)
  have x0s : ‖x0‖ = 1 := by
    refine le_antisymm (by simpa using hx0) (not_lt.1 fun h => zU ?_)
    rw [← e0, ← ke]
    exact mem_image_of_mem _ (by simpa using h)
  set σ : ℝ → ℂ := fun θ => x0 * exp (θ * I) with hσ
  have σn : ∀ θ, ‖σ θ‖ = 1 := fun θ => by
    rw [hσ]; simp only [norm_mul, x0s, norm_exp_ofReal_mul_I, one_mul]
  have σm : ∀ θ, σ θ ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [σn θ]
  have σ0 : σ 0 = x0 := by simp [hσ]
  have σc : Continuous σ := by rw [hσ]; fun_prop
  have kσ : Continuous fun θ => k (σ θ) := kc.comp_continuous σc σm
  have zl : z ∈ range lam := (L.far z (le_of_eq zm.symm)).2 zh
  have zmu : z ∉ range mu := fun h => ne (zh.symm.trans ((M.far z (le_of_eq zm.symm)).1 h))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
    ((closed_range M.line).isOpen_compl.inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re)) z
    ⟨zmu, by show (0 : ℝ) < z.re; rw [zm]; exact hm⟩
  set r' := min r (h1 - h0) with hr'
  have r'0 : 0 < r' := lt_min hr (sub_pos.2 h01)
  have hn : ∀ᶠ θ in 𝓝 (0 : ℝ), k (σ θ) ∈ pt '' ball z r' := by
    refine kσ.continuousAt.preimage_mem_nhds ?_
    rw [σ0, e0]
    exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨z, mem_ball_self r'0, rfl⟩
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hn
  set δ := min (ε / 2) 1 with hδ
  have δ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hin : ∀ θ ∈ Icc (-δ) δ, ∃ ζ ∈ range lam, pt ζ = k (σ θ) ∧ ζ ∈ ball z r' := by
    intro θ hθ
    have d : dist θ 0 < ε := by
      rw [Real.dist_eq, sub_zero]
      exact ((abs_le.2 hθ).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    obtain ⟨ζ, hζ, e⟩ := hε' d
    refine ⟨ζ, ?_, e, hζ⟩
    have zc : pt ζ ∈ closure U := e ▸ image_closed_sub kc ke (mem_image_of_mem _ (σm θ))
    have ζmu : ζ ∉ range mu := (hb (ball_subset_ball (min_le_left _ _) hζ)).1
    have ζre : 0 < ζ.re := (hb (ball_subset_ball (min_le_left _ _) hζ)).2
    by_cases hre : ζ.re < m
    · have ζU : pt ζ ∉ U := by
        intro h
        rw [e, ← ke] at h
        obtain ⟨x, hx, ex⟩ := h
        have : x = σ θ := ki (ball_subset_closedBall hx) (σm θ) ex
        rw [this, mem_ball_zero_iff, σn] at hx
        exact lt_irrefl _ hx
      by_contra ζl
      have : ζ ∉ range β ∪ range γ := by
        rw [hsplit]; exact fun h => h.elim ζl ζmu
      exact ζU (mem_of_closure P lb lg zc ⟨ζre, hre⟩ (fun h => this (Or.inl h))
        fun h => this (Or.inr h))
    · have ζm : ζ.re = m := le_antisymm (re_le P zc).2 (not_lt.1 hre)
      have hy := P.heights ζ ζm zc
      by_cases hint : ζ.im ∈ Ioo h0 h1
      · exact absurd ⟨ζ, ζm, hint, zc⟩ hno
      have : ζ.im = hl := by
        have hd : |ζ.im - z.im| < h1 - h0 := by
          have := abs_im_le_norm (ζ - z)
          rw [sub_im] at this
          rw [mem_ball, dist_eq_norm] at hζ
          exact this.trans_lt (hζ.trans_le (min_le_right _ _))
        have ends : ζ.im = h0 ∨ ζ.im = h1 := by
          rcases eq_or_lt_of_le hy.1 with a | a
          · exact Or.inl a.symm
          rcases eq_or_lt_of_le hy.2 with b | b
          · exact Or.inr b
          exact absurd ⟨a, b⟩ hint
        rw [abs_lt, zh] at hd
        rcases ends with a | a <;> rcases hcl with b | b <;> rw [a, b] at hd ⊢
        · linarith [hd.1]
        · linarith [hd.2]
      exact (L.far ζ (le_of_eq ζm.symm)).2 this
  -- the preimages along the line
  let e := (embedding L.line).toHomeomorph
  have hrange : ∀ θ : Icc (-δ) δ, value (k (σ θ.1)) ∈ range lam ∧
      pt (value (k (σ θ.1))) = k (σ θ.1) := by
    intro θ
    obtain ⟨ζ, a, b, -⟩ := hin θ.1 θ.2
    have : value (k (σ θ.1)) = ζ := by rw [← b]; rfl
    rw [this]; exact ⟨a, b⟩
  have vc : Continuous fun θ : Icc (-δ) δ => value (k (σ θ.1)) := by
    have e' : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e'.continuous_iff]
    have : (pt ∘ fun θ : Icc (-δ) δ => value (k (σ θ.1))) = fun θ => k (σ θ.1) :=
      funext fun θ => (hrange θ).2
    rw [this]
    exact kσ.comp continuous_subtype_val
  set τ : Icc (-δ) δ → ℝ := fun θ => e.symm ⟨value (k (σ θ.1)), (hrange θ).1⟩ with hτ
  have τc : Continuous τ := e.symm.continuous.comp (vc.subtype_mk _)
  have τl : ∀ θ, lam (τ θ) = value (k (σ θ.1)) := fun θ => by
    have := e.apply_symm_apply ⟨value (k (σ θ.1)), (hrange θ).1⟩
    exact congrArg Subtype.val this
  set T : ℝ → ℝ := fun θ => τ (projIcc (-δ) δ (by linarith) θ) with hT
  have Tc : Continuous T := τc.comp continuous_projIcc
  have Tv : ∀ θ (hθ : θ ∈ Icc (-δ) δ), T θ = τ ⟨θ, hθ⟩ := fun θ hθ => by
    rw [hT]; simp only [projIcc_of_mem _ hθ]
  have Tl : ∀ θ ∈ Icc (-δ) δ, pt (lam (T θ)) = k (σ θ) := fun θ hθ => by
    rw [Tv θ hθ, τl]; exact (hrange ⟨θ, hθ⟩).2
  have σinj : InjOn σ (Icc (-δ) δ) := by
    intro a ha b hb' hab
    have x0n : x0 ≠ 0 := norm_ne_zero_iff.1 (by rw [x0s]; exact one_ne_zero)
    have h := mul_left_cancel₀ x0n hab
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have him := congrArg Complex.im hn
    simp at him
    have d1 : δ ≤ 1 := min_le_right _ _
    have b1 : |a - b| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb'.1, hb'.2]
    have n0 : n = 0 := by
      by_contra n0
      have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
      have : a - b = n * (2 * Real.pi) := by linarith
      rw [this, abs_mul, abs_of_pos Real.two_pi_pos] at b1
      nlinarith [Real.pi_gt_three]
    rw [n0] at him; simpa using him
  have Tinj : InjOn T (Icc (-δ) δ) := by
    intro a ha b hb' hab
    refine σinj ha hb' (ki (σm a) (σm b) ?_)
    rw [← Tl a ha, ← Tl b hb', hab]
  have T0 : lam (T 0) = z := by
    have h0m : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, δ0.le⟩
    have := Tl 0 h0m
    rw [σ0, e0] at this
    exact OnePoint.coe_injective this
  have hnb : T '' Icc (-δ) δ ∈ 𝓝 (T 0) := by
    have h0m : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, δ0⟩
    have l1 : -δ < 0 := h0m.1
    have l2 : (0 : ℝ) < δ := h0m.2
    have m0 : (0 : ℝ) ∈ Icc (-δ) δ := Ioo_subset_Icc_self h0m
    have ml : -δ ∈ Icc (-δ) δ := left_mem_Icc.2 (by linarith)
    have mr : δ ∈ Icc (-δ) δ := right_mem_Icc.2 (by linarith)
    rcases Tc.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) Tinj with s | s
    · exact mem_of_superset (Icc_mem_nhds (s ml m0 l1) (s m0 mr l2))
        (intermediate_value_Icc (by linarith) Tc.continuousOn)
    · exact mem_of_superset (Icc_mem_nhds (s m0 mr l2) (s ml m0 l1))
        (intermediate_value_Icc' (by linarith) Tc.continuousOn)
  -- points of the far ray next to the corner lie on the arc
  set ray : ℝ → ℂ := fun x => z + x with hray
  have rmem : ∀ x : ℝ, 0 ≤ x → ray x ∈ range lam := fun x hx =>
    (L.far _ (by simp [hray, zm, hx])).2 (by simp [hray, zh])
  have rc : ContinuousOn (fun x => Function.invFun lam (ray x)) (Ici 0) := by
    rw [(embedding L.line).continuousOn_iff]
    refine ContinuousOn.congr (f := ray) (by rw [hray]; fun_prop) fun x hx => ?_
    exact Function.invFun_eq (rmem x hx)
  have r0 : Function.invFun lam (ray 0) = T 0 := by
    refine L.line.inj ?_
    rw [Function.invFun_eq (rmem 0 le_rfl), T0]
    simp [hray]
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), Function.invFun lam (ray x) ∈ T '' Icc (-δ) δ := by
    have h := (rc 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    change Tendsto _ _ (𝓝 (Function.invFun lam (ray 0))) at h
    rw [r0] at h
    exact h.eventually_mem hnb
  obtain ⟨x, ⟨θ, hθ, eθ⟩, hx⟩ := (hev.and self_mem_nhdsWithin).exists
  have hx' : (0 : ℝ) < x := hx
  have ex : lam (T θ) = ray x := by rw [eθ]; exact Function.invFun_eq (rmem x hx'.le)
  have : pt (ray x) ∈ closure U := by
    rw [← ex, Tl θ hθ]
    exact image_closed_sub kc ke (mem_image_of_mem _ (σm θ))
  have := (re_le P this).2
  simp [hray, zm] at this
  linarith

/-- Near an inner point of the far segment the chamber fills the half disk. -/
theorem half_disk (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (B : Bank m h0 β) (C : Bank m h1 γ)
    {w : ℂ} (wm : w.re = m) (wi : w.im ∈ Ioo h0 h1) (hw : pt w ∈ closure U) :
    ∃ r > 0, ∀ z ∈ ball w r, z.re < m → pt z ∈ U := by
  have nb : w ∉ range β := fun h => wi.1.ne' ((B.far w wm.ge).1 h)
  have ng : w ∉ range γ := fun h => wi.2.ne ((C.far w wm.ge).1 h)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
    (((closed_range B.line).union (closed_range C.line)).isOpen_compl.inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re)) w
    ⟨fun h => h.elim nb ng, by show (0 : ℝ) < w.re; rw [wm]; exact hm⟩
  refine ⟨r, hr, fun z hz zm => ?_⟩
  have cW : Convex ℝ (ball w r ∩ {z : ℂ | z.re < m}) :=
    (convex_ball w r).inter (convex_halfSpace_re_lt m)
  have sub : ball w r ∩ {z : ℂ | z.re < m} ⊆
      {z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ) := fun ζ h =>
    ⟨⟨(hb h.1).2, h.2⟩, (hb h.1).1⟩
  have hn : pt '' ball w r ∈ 𝓝 (pt w) :=
    (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨w, mem_ball_self hr, rfl⟩
  obtain ⟨v, ⟨ζ, hζ, rfl⟩, hv⟩ := mem_closure_iff_nhds.1 hw _ hn
  have ζm : ζ.re < m := by
    obtain ⟨a, ha, e⟩ := P.strip hv
    exact (OnePoint.coe_injective e) ▸ ha.2
  exact P.comp _ cW.isPreconnected sub ⟨pt ζ, ⟨ζ, ⟨hζ, ζm⟩, rfl⟩, hv⟩ ⟨z, ⟨hz, zm⟩, rfl⟩

theorem all_heights (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) : ∀ y ∈ Ioo h0 h1, pt ((m : ℂ) + y * I) ∈ closure U := by
  have pc : Continuous fun y : ℝ => pt ((m : ℂ) + y * I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have start : ∃ w : ℂ, w.re = m ∧ w.im ∈ Ioo h0 h1 ∧ pt w ∈ closure U := by
    obtain ⟨z, zm, hz⟩ := P.reaches
    have hy := P.heights z zm hz
    rcases eq_or_lt_of_le hy.1 with a | a
    · exact interior_height P hm h01 B.line C.line B C h01.ne (Or.inl rfl) rfl zm a.symm hz
    rcases eq_or_lt_of_le hy.2 with b | b
    · exact interior_height P hm h01 B.line C.line C B h01.ne' (Or.inr rfl) (union_comm _ _) zm b hz
    exact ⟨z, zm, ⟨a, b⟩, hz⟩
  obtain ⟨w, wm, wi, hw⟩ := start
  set Z : Set ℝ := {y | pt ((m : ℂ) + y * I) ∈ closure U} with hZ
  have ew : (m : ℂ) + w.im * I = w := by
    apply Complex.ext <;> simp [wm]
  have sub : Ioo h0 h1 ⊆ Z := by
    refine (isPreconnected_Ioo).subset_of_closure_inter_subset (u := interior Z) isOpen_interior
      ⟨w.im, wi, ?_⟩ ?_ |>.trans interior_subset
    all_goals
      have opn : ∀ y ∈ Ioo h0 h1, y ∈ Z → y ∈ interior Z := by
        intro y hy hyZ
        obtain ⟨r, hr, hh⟩ := half_disk P hm B C (w := (m : ℂ) + y * I) (by simp)
          (by simpa using hy) hyZ
        refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨r, hr, fun y' hy' => ?_⟩)
        have : (m : ℂ) + y' * I ∈ closure {z : ℂ | z ∈ ball ((m : ℂ) + y * I) r ∧ z.re < m} := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have d : |y' - y| < r := by rwa [Metric.mem_ball, Real.dist_eq] at hy'
          set t := min (ε / 2) ((r - |y' - y|) / 2) with ht
          have t0 : 0 < t := lt_min (half_pos hε) (half_pos (sub_pos.2 d))
          have nt : ‖(-t : ℂ)‖ = t := by
            rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg t0.le]
          refine ⟨(m : ℂ) + y' * I + (-t : ℂ), ⟨?_, by simp [t0]⟩, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm]
            have : (m : ℂ) + y' * I + (-t : ℂ) - ((m : ℂ) + y * I) =
                ((y' - y : ℝ) : ℂ) * I + (-t : ℂ) := by push_cast; ring
            rw [this]
            refine (norm_add_le _ _).trans_lt ?_
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, nt]
            linarith [min_le_right (ε / 2) ((r - |y' - y|) / 2)]
          · rw [dist_self_add_right, nt]
            exact (min_le_left _ _).trans_lt (half_lt_self hε)
        refine closure_minimal (t := pt ⁻¹' closure U) (fun z hz => ?_)
          (isClosed_closure.preimage OnePoint.continuous_coe) this
        exact subset_closure (hh z hz.1 hz.2)
    · exact opn _ wi (by rw [hZ, mem_setOf_eq, ew]; exact hw)
    · rintro y ⟨hy, hyI⟩
      have : y ∈ Z := closure_minimal interior_subset (isClosed_closure.preimage pc) hy
      exact opn y hyI this
  exact fun y hy => sub hy

theorem Pocket.unique (P : Pocket m h0 h1 β γ U) (P' : Pocket m h0 h1 β γ U') (hm : 0 < m)
    (h01 : h0 < h1) (B : Bank m h0 β) (C : Bank m h1 γ) : U = U' := by
  have key : ∀ V W : Set Sph, Pocket m h0 h1 β γ V → Pocket m h0 h1 β γ W → V ⊆ W := by
    intro V W PV PW
    have mid : (h0 + h1) / 2 ∈ Ioo h0 h1 := ⟨by linarith, by linarith⟩
    set w : ℂ := (m : ℂ) + ((h0 + h1) / 2 : ℝ) * I with hw
    have wm : w.re = m := by simp [hw]
    have wi : w.im ∈ Ioo h0 h1 := by simpa [hw] using mid
    obtain ⟨r, hr, hh⟩ := half_disk PV hm B C wm wi (all_heights PV hm h01 B C _ mid)
    obtain ⟨r', hr', hh'⟩ := half_disk PW hm B C wm wi (all_heights PW hm h01 B C _ mid)
    set t := min r r' / 2 with ht
    have t0 : 0 < t := half_pos (lt_min hr hr')
    have tr : t < r := (half_lt_self (lt_min hr hr')).trans_le (min_le_left _ _)
    have tr' : t < r' := (half_lt_self (lt_min hr hr')).trans_le (min_le_right _ _)
    set z : ℂ := w - t with hz
    have d : dist z w = t := by
      rw [dist_eq_norm, hz]
      simp [abs_of_pos t0]
    have zm : z.re < m := by simp [hz, wm, t0]
    have zV : pt z ∈ V := hh z (by rw [Metric.mem_ball, d]; exact tr) zm
    have zW : pt z ∈ W := hh' z (by rw [Metric.mem_ball, d]; exact tr') zm
    have e : pt '' (pt ⁻¹' V) = V := image_preimage_eq_of_subset (PV.strip.trans (image_subset_range _ _))
    have pc : IsPreconnected (pt ⁻¹' V) := by
      have i : IsInducing pt := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing
      rw [← i.isPreconnected_image, e]
      exact preconnected_model PV
    have sub : pt ⁻¹' V ⊆ {z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ) := by
      intro ζ hζ
      obtain ⟨a, ha, ea⟩ := PV.strip hζ
      exact ⟨(OnePoint.coe_injective ea) ▸ ha, fun h => h.elim (PV.free ζ hζ).1 (PV.free ζ hζ).2⟩
    have := PW.comp _ pc sub ⟨pt z, ⟨z, zV, rfl⟩, zW⟩
    rwa [e] at this
  exact (key U U' P P').antisymm (key U' U P' P)

theorem sub_up (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) {z : ℂ} (hz : pt z ∈ U) : z ∈ upSet β := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := B.line.sides
  have mid : (h0 + h1) / 2 ∈ Ioo h0 h1 := ⟨by linarith, by linarith⟩
  set w : ℂ := (m : ℂ) + ((h0 + h1) / 2 : ℝ) * I with hw
  have wm : w.re = m := by simp [hw]
  have wi : w.im ∈ Ioo h0 h1 := by simpa [hw] using mid
  obtain ⟨r, hr, hh⟩ := half_disk P hm B C wm wi (all_heights P hm h01 B C _ mid)
  obtain ⟨M, hM⟩ := B.bdd
  have wU : w ∈ upSet β := mem_up_far B.line (fun t => (hM t).1)
    (fun ζ hζ hre => ((B.far ζ hre).1 hζ).le) wm.ge wi.1
  obtain ⟨r', hr', hu⟩ := Metric.isOpen_iff.1 hU w wU
  set t := min r r' / 2 with ht
  have t0 : 0 < t := half_pos (lt_min hr hr')
  have tr : t < r := (half_lt_self (lt_min hr hr')).trans_le (min_le_left _ _)
  have tr' : t < r' := (half_lt_self (lt_min hr hr')).trans_le (min_le_right _ _)
  set v : ℂ := w - t with hv
  have d : dist v w = t := by
    rw [dist_eq_norm, hv]
    simp [abs_of_pos t0]
  have vU : pt v ∈ U := hh v (by rw [Metric.mem_ball, d]; exact tr) (by simp [hv, wm, t0])
  have vu : v ∈ upSet β := hu (by rw [Metric.mem_ball, d]; exact tr')
  have e : pt '' (pt ⁻¹' U) = U := image_preimage_eq_of_subset (P.strip.trans (image_subset_range _ _))
  have pc : IsPreconnected (pt ⁻¹' U) := by
    have i : IsInducing pt := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing
    rw [← i.isPreconnected_image, e]
    exact preconnected_model P
  have sub : pt ⁻¹' U ⊆ upSet β ∪ downSet β := by
    intro ζ hζ
    rw [hcov]; exact (P.free ζ hζ).1
  exact pc.subset_left_of_subset_union hU hD hdis sub ⟨v, vU, vu⟩ hz

/-- The chamber of the far edge enters at the last common point of the two lines. -/
theorem Pocket.no_later (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) (le : Below β γ) {sq tq sp tp : ℝ} (eq : β sq = γ tq) (ep : β sp = γ tp)
    (lt : sq < sp) (hq : pt (β sq) ∈ closure U) : False := by
  obtain ⟨k, kc, ki, ke⟩ := P.model
  set mid := (h0 + h1) / 2 with hmid
  have mid0 : h0 < mid := by rw [hmid]; linarith
  have mid1 : mid < h1 := by rw [hmid]; linarith
  set w : ℂ := (m : ℂ) + (mid : ℝ) * I with hw
  have wm : w.re = m := by simp [hw]
  have wi : w.im = mid := by simp [hw]
  set q := β sq with hqd
  have hwc : pt w ∈ closure U := all_heights P hm h01 B C _ ⟨mid0, mid1⟩
  have wb : w ∉ range β := fun h => mid0.ne' (wi.symm.trans ((B.far w wm.ge).1 h))
  have wg : w ∉ range γ := fun h => mid1.ne (wi.symm.trans ((C.far w wm.ge).1 h))
  have qw : q ≠ w := fun h => wb (h ▸ mem_range_self sq)
  have bd : ∀ z : ℂ, pt z ∈ closure U → pt z ∉ U → ∃ x, ‖x‖ = 1 ∧ k x = pt z := by
    intro z hz zU
    obtain ⟨x, hx, ex⟩ := closure_model kc ke hz
    refine ⟨x, le_antisymm (by simpa using hx) (not_lt.1 fun h => zU ?_), ex⟩
    rw [← ex, ← ke]
    exact mem_image_of_mem _ (by simpa using h)
  obtain ⟨xq, nq, eq_k⟩ := bd q hq fun h => (P.free _ h).1 (mem_range_self sq)
  obtain ⟨xw, nw, ew_k⟩ := bd w hwc fun h => by
    obtain ⟨a, ha, ea⟩ := P.strip h
    have : a = w := OnePoint.coe_injective ea
    exact absurd (this ▸ ha.2) (by rw [wm]; exact lt_irrefl _)
  have xne : xq ≠ xw := by
    intro h
    rw [h, ew_k] at eq_k
    exact qw (OnePoint.coe_injective eq_k).symm
  set c : ℝ → ℂ := fun τ => (1 - τ) • xq + τ • xw with hc
  have cin : ∀ τ ∈ Ioo (0 : ℝ) 1, c τ ∈ ball (0 : ℂ) 1 := by
    intro τ hτ
    rw [mem_ball_zero_iff]
    exact norm_combo_lt_of_ne nq.le nw.le xne (sub_pos.2 hτ.2) hτ.1 (by ring)
  have ccl : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ closedBall (0 : ℂ) 1 := fun τ hτ =>
    (convex_closedBall (0 : ℂ) 1) (by simp [nq]) (by simp [nw]) (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  have c0 : c 0 = xq := by simp [hc]
  have c1 : c 1 = xw := by simp [hc]
  set δ : ℝ → ℂ := fun τ => value (k (c (projIcc 0 1 zero_le_one τ))) with hδ
  have δpt : ∀ τ ∈ Icc (0 : ℝ) 1, pt (δ τ) = k (c τ) := by
    intro τ hτ
    have e : δ τ = value (k (c τ)) := by rw [hδ]; simp only [projIcc_of_mem _ hτ]
    have fin : ∃ z, k (c τ) = pt z := by
      rcases eq_or_lt_of_le hτ.1 with a | a
      · exact ⟨q, by rw [← a, c0, eq_k]⟩
      rcases eq_or_lt_of_le hτ.2 with b | b
      · exact ⟨w, by rw [b, c1, ew_k]⟩
      obtain ⟨z, -, ez⟩ := P.strip (ke ▸ mem_image_of_mem _ (cin τ ⟨a, b⟩))
      exact ⟨z, ez.symm⟩
    obtain ⟨z, hz⟩ := fin
    rw [e, hz]; rfl
  have δin : ∀ τ ∈ Ioo (0 : ℝ) 1, pt (δ τ) ∈ U := fun τ hτ => by
    rw [δpt τ (Ioo_subset_Icc_self hτ), ← ke]
    exact mem_image_of_mem _ (cin τ hτ)
  have δinj : InjOn δ (Icc 0 1) := by
    intro a ha b hb hab
    have h := congrArg pt hab
    rw [δpt a ha, δpt b hb] at h
    have h' : c a = c b := ki (ccl a ha) (ccl b hb) h
    have : (a - b) • (xw - xq) = 0 := by
      have : (a - b) • (xw - xq) = c a - c b := by simp only [hc]; module
      rw [this, h', sub_self]
    rcases smul_eq_zero.1 this with z | z
    · exact sub_eq_zero.1 z
    · exact absurd (sub_eq_zero.1 z).symm xne
  have δc : Continuous δ := by
    have e' : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e'.continuous_iff]
    have e : (pt ∘ δ) = fun τ => k (c (projIcc 0 1 zero_le_one τ)) := by
      funext τ
      have h := δpt _ (projIcc 0 1 zero_le_one τ).2
      have d : δ (projIcc 0 1 zero_le_one τ) = δ τ := by
        rw [hδ]; simp only [projIcc_val]
      rwa [d] at h
    rw [e]
    have cc : Continuous c := by rw [hc]; fun_prop
    exact kc.comp_continuous (cc.comp (continuous_subtype_val.comp continuous_projIcc))
      fun τ => ccl _ (projIcc 0 1 zero_le_one τ).2
  have δ0 : δ 0 = q := by
    have h := δpt 0 (left_mem_Icc.2 zero_le_one)
    rw [c0, eq_k] at h
    exact OnePoint.coe_injective h
  have δ1 : δ 1 = w := by
    have h := δpt 1 (right_mem_Icc.2 zero_le_one)
    rw [c1, ew_k] at h
    exact OnePoint.coe_injective h
  -- the separating line: `β` to `q`, through the chamber to `w`, and out
  set g : ℝ → ℂ := fun t => if t ≤ sq then β t else
    if t ≤ sq + 1 then δ (t - sq) else w + ((t - sq - 1 : ℝ) : ℂ) with hg
  have g1 : ∀ t ≤ sq, g t = β t := fun t h => by rw [hg]; simp only [if_pos h]
  have g2 : ∀ t, sq < t → t ≤ sq + 1 → g t = δ (t - sq) := fun t a b => by
    rw [hg]; simp only [if_neg (not_le.2 a), if_pos b]
  have g3 : ∀ t, sq + 1 < t → g t = w + ((t - sq - 1 : ℝ) : ℂ) := fun t a => by
    rw [hg]; simp only [if_neg (not_le.2 ((lt_add_one sq).trans a)), if_neg (not_le.2 a)]
  have gre : ∀ t, sq + 1 < t → (g t).re = m + (t - sq - 1) := fun t a => by
    rw [g3 t a]; simp [wm]
  have gim : ∀ t, sq + 1 < t → (g t).im = mid := fun t a => by rw [g3 t a]; simp [wi]
  have gc : Continuous g := by
    rw [hg]
    refine Continuous.if_le B.line.cont ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (δc.comp (by fun_prop)) (by fun_prop) continuous_id
        continuous_const fun t h => ?_
      subst h
      simp [δ1]
    · intro t h
      subst h
      simp [δ0, hqd]
  -- the three parts are disjoint
  have mem3 : ∀ t, (t ≤ sq) ∨ (sq < t ∧ t ≤ sq + 1) ∨ sq + 1 < t := by
    intro t
    rcases le_or_gt t sq with a | a
    · exact Or.inl a
    rcases le_or_gt t (sq + 1) with b | b
    · exact Or.inr (Or.inl ⟨a, b⟩)
    exact Or.inr (Or.inr b)
  have δβ : ∀ τ ∈ Ioc (0 : ℝ) 1, δ τ ∉ range β := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with a | a
    · rw [a, δ1]; exact wb
    exact (P.free _ (δin τ ⟨hτ.1, a⟩)).1
  have δre : ∀ τ ∈ Ioo (0 : ℝ) 1, (δ τ).re < m := by
    intro τ hτ
    obtain ⟨a, ha, ea⟩ := P.strip (δin τ hτ)
    exact (OnePoint.coe_injective ea) ▸ ha.2
  have δre' : ∀ τ ∈ Ioc (0 : ℝ) 1, (δ τ).re ≤ m := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with a | a
    · rw [a, δ1, wm]
    exact (δre τ ⟨hτ.1, a⟩).le
  have range_far : ∀ t, sq + 1 < t → g t ∉ range β := by
    intro t a h
    have := (B.far _ (by rw [gre t a]; linarith)).1 h
    rw [gim t a] at this
    exact mid0.ne' this
  have τm : ∀ t, sq < t → t ≤ sq + 1 → t - sq ∈ Ioc (0 : ℝ) 1 := fun t a b =>
    ⟨sub_pos.2 a, by linarith⟩
  have inj12 : ∀ a b, a ≤ sq → sq < b → g a ≠ g b := by
    intro a b ha hb h
    rw [g1 a ha] at h
    rcases le_or_gt b (sq + 1) with c' | c'
    · rw [g2 b hb c'] at h
      exact δβ _ (τm b hb c') ⟨a, h⟩
    · exact range_far b c' ⟨a, h⟩
  have inj23 : ∀ a b, sq < a → a ≤ sq + 1 → sq + 1 < b → g a ≠ g b := by
    intro a b ha ha' hb h
    have h1 := congrArg Complex.re h
    rw [g2 a ha ha', gre b hb] at h1
    linarith [δre' _ (τm a ha ha')]
  have ginj : Function.Injective g := by
    intro a b h
    rcases mem3 a with a1 | a2 | a3 <;> rcases mem3 b with b1 | b2 | b3
    · rw [g1 a a1, g1 b b1] at h; exact B.line.inj h
    · exact absurd h (inj12 a b a1 b2.1)
    · exact absurd h (inj12 a b a1 (by linarith))
    · exact absurd h.symm (inj12 b a b1 a2.1)
    · rw [g2 a a2.1 a2.2, g2 b b2.1 b2.2] at h
      have := δinj (Ioc_subset_Icc_self (τm a a2.1 a2.2))
        (Ioc_subset_Icc_self (τm b b2.1 b2.2)) h
      linarith
    · exact absurd h (inj23 a b a2.1 a2.2 b3)
    · exact absurd h.symm (inj12 b a b1 (by linarith))
    · exact absurd h.symm (inj23 b a b2.1 b2.2 a3)
    · have := congrArg Complex.re h
      rw [gre a a3, gre b b3] at this
      linarith
  have gl : ProperLine g := by
    refine ⟨gc, ginj, ?_, ?_⟩
    · refine B.line.lo.congr' ?_
      filter_upwards [eventually_le_atBot sq] with t ht
      simp only [Function.comp, g1 t ht]
    · have h : Tendsto (fun t : ℝ => t + (m - sq - 1)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (sq + 1)] with t ht
      simp only [Function.comp, gre t ht]; ring
  obtain ⟨gU, gD, gdis, gcov, -⟩ := gl.sides
  obtain ⟨bU, bD, bdis, bcov, -⟩ := B.line.sides
  -- the line `g` lies above `β`
  have gsub : range g ⊆ closure (upSet β) := by
    rintro _ ⟨t, rfl⟩
    rcases mem3 t with a | a | a
    · rw [g1 t a]; exact (B.line.subset_closure_sides (mem_range_self t)).1
    · rw [g2 t a.1 a.2]
      have hτ := τm t a.1 a.2
      refine subset_closure ?_
      rcases eq_or_lt_of_le hτ.2 with b | b
      · rw [b, δ1]
        obtain ⟨M, hM⟩ := B.bdd
        exact mem_up_far B.line (fun t => (hM t).1) (fun ζ hζ hre => ((B.far ζ hre).1 hζ).le)
          wm.ge (wi.symm ▸ mid0)
      · exact sub_up P hm h01 B C (δin _ ⟨hτ.1, b⟩)
    · obtain ⟨M, hM⟩ := B.bdd
      refine subset_closure (mem_up_far B.line (fun t => (hM t).1)
        (fun ζ hζ hre => ((B.far ζ hre).1 hζ).le) (by rw [gre t a]; linarith) ?_)
      rw [gim t a]; exact mid0
  have dsub : downSet β ⊆ downSet g := IGBlueprint.Lib.N29_11Fin.down_sub_of_up B.line gl gsub
  -- the part of `γ` beyond the common point is above `g`
  have order := @IGBlueprint.Lib.N77_2Fin.contact_order β γ B.line C.line le
  have off : ∀ t, tq < t → γ t ∉ range g := by
    rintro t ht ⟨s, hs⟩
    rcases mem3 s with a | a | a
    · rw [g1 s a] at hs
      rcases eq_or_lt_of_le a with e | e
      · rw [e, ← hqd, eq] at hs
        exact ht.ne (C.line.inj hs)
      · exact lt_asymm ht (order hs eq e)
    · rw [g2 s a.1 a.2] at hs
      have hτ := τm s a.1 a.2
      rcases eq_or_lt_of_le hτ.2 with b | b
      · rw [b, δ1] at hs; exact wg ⟨t, hs.symm⟩
      · exact (P.free _ (δin _ ⟨hτ.1, b⟩)).2 ⟨t, hs.symm⟩
    · have := (C.far (g s) (by rw [gre s a]; linarith)).1 (hs ▸ mem_range_self t)
      rw [gim s a] at this
      exact mid1.ne this
  have pcγ : IsPreconnected (γ '' Ioi tq) := isPreconnected_Ioi.image _ C.line.cont.continuousOn
  have subγ : γ '' Ioi tq ⊆ upSet g ∪ downSet g := by
    rintro _ ⟨t, ht, rfl⟩
    rw [gcov]; exact off t ht
  have meet : (γ '' Ioi tq ∩ upSet g).Nonempty := by
    obtain ⟨t, ht, ht'⟩ := ((C.line.hi.eventually_ge_atTop (m + 1)).and
      (eventually_gt_atTop tq)).exists
    refine ⟨γ t, ⟨t, ht', rfl⟩, ?_⟩
    have tm : m ≤ (γ t).re := by
      have : m + 1 ≤ (γ t).re := ht
      linarith
    have ti : (γ t).im = h1 := (C.far _ tm).1 (mem_range_self t)
    obtain ⟨M, hM⟩ := B.bdd
    have gb : ∀ s, (g s).im < max M (max (mid + 1) (sSup ((fun τ => (δ τ).im) '' Icc 0 1) + 1)) := by
      intro s
      rcases mem3 s with a | a | a
      · rw [g1 s a]; exact (hM s).1.trans_le (le_max_left _ _)
      · rw [g2 s a.1 a.2]
        have hτ := Ioc_subset_Icc_self (τm s a.1 a.2)
        have bb : BddAbove ((fun τ => (δ τ).im) '' Icc (0 : ℝ) 1) :=
          (isCompact_Icc.image (continuous_im.comp δc)).bddAbove
        have := le_csSup bb (mem_image_of_mem _ hτ)
        exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
      · rw [gim s a]
        exact lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    refine mem_up_far gl gb (h := mid) ?_ tm (ti.symm ▸ mid1)
    rintro _ ⟨s, rfl⟩ hre
    rcases mem3 s with a | a | a
    · rw [g1 s a] at hre ⊢
      rw [(B.far _ hre).1 (mem_range_self s)]; exact mid0.le
    · rw [g2 s a.1 a.2] at hre ⊢
      have hτ := τm s a.1 a.2
      rcases eq_or_lt_of_le hτ.2 with b | b
      · rw [b, δ1, wi]
      · exact absurd hre (not_le.2 (δre _ ⟨hτ.1, b⟩))
    · rw [gim s a]
  have allup := pcγ.subset_left_of_subset_union gU gD gdis subγ meet
  have pup : β sp ∈ upSet g := by
    rw [ep]
    exact allup ⟨tp, order eq ep lt, rfl⟩
  have pdown : β sp ∈ closure (downSet g) :=
    closure_mono dsub (B.line.subset_closure_sides (mem_range_self sp)).2
  have : Disjoint (upSet g) (closure (downSet g)) := gdis.closure_right gU
  exact this.le_bot ⟨pup, pdown⟩

end Pocket

end IGBlueprint.Lib.N78_LastChamber
