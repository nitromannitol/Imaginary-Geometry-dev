import IGBlueprint.Lib.N27_4_CutAngle
import IGBlueprint.Lib.N27_4_CutMap
import IGBlueprint.Lib.N27_4TipOrder

/-! The integer in the angle clause of the cut is zero (Node 27.4, H3d).

Far out the corridor chart is close to an affine map, and near one real point the angle of the cut
map is small. Both lifts are therefore pinned at a far contact, and the two sides of the lifted
identity differ by less than one turn. -/

open Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.N27_4HeldCut
open N27_4LandingAngle
open IGBlueprint.Lib.N4_2 (dd)
open QuantumZipper (Hbar)

/-! ### Lifts -/

theorem argOf_sub_div {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x - y) (z / w) := by
  refine ⟨div_ne_zero hz.1 hw.1, ?_⟩
  have h1 : cis (x - y) = cis x / cis y := by
    unfold cis
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [norm_div, h1, Complex.ofReal_div, div_mul_div_comm, ← hz.2, ← hw.2]

theorem re_of_argOf {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.re = ‖z‖ * Real.cos x := by
  conv_lhs => rw [h.2]
  rw [Complex.re_ofReal_mul]
  unfold cis
  rw [Complex.exp_ofReal_mul_I_re]

theorem re_pos_of_argOf {x : ℝ} {z : ℂ} (h : ArgOf x z) (hx : |x| < π / 2) : 0 < z.re := by
  rw [re_of_argOf h]
  exact mul_pos (norm_pos_iff.2 h.1) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hx))

theorem re_pos_of_near_one {q : ℂ} (h : ‖q - 1‖ < 1) : 0 < q.re := by
  have h1 := (Complex.abs_re_le_norm (q - 1)).trans_lt h
  rw [Complex.sub_re, Complex.one_re, abs_lt] at h1
  linarith [h1.1]

theorem arg_mem_of_mem_H {z : ℂ} (h : z ∈ QuantumZipper.H) : arg z ∈ Ioo 0 π := by
  have h' : 0 < z.im := h
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h'.le) fun e => ?_,
    arg_lt_pi_iff.2 (Or.inr h'.ne')⟩
  exact h'.ne' (arg_eq_zero_iff.1 e.symm).2

theorem exists_arg_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q : ℂ, ‖q - 1‖ < δ → |arg q| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (continuousAt_arg one_mem_slitPlane) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun q hq => ?_⟩
  have h1 := h (x := q) (by rw [dist_eq_norm]; exact hq.trans_le (min_le_left _ _))
  rwa [arg_one, Real.dist_eq, sub_zero] at h1

/-- A lift of a family with positive real part is the principal argument once it is so at one
point. -/
theorem lift_near_one {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsPreconnected S)
    {N : E → ℝ} {q : E → ℂ} {θ : ℝ} (hN : ContinuousOn N S) (hq : ContinuousOn q S)
    (hre : ∀ s ∈ S, 0 < (q s).re) (ha : ∀ s ∈ S, ArgOf (N s - θ) (q s)) {s₀ : E} (h0 : s₀ ∈ S)
    (hN0 : N s₀ - θ = arg (q s₀)) : ∀ s ∈ S, N s - θ = arg (q s) := by
  have hqc : ContinuousOn (fun s => arg (q s)) S := fun s hs =>
    (continuousAt_arg (Or.inl (hre s hs))).comp_continuousWithinAt (hq s hs)
  have hne : ∀ s ∈ S, q s ≠ 0 := fun s hs h => by
    have h1 := hre s hs
    rw [h] at h1
    simp at h1
  exact N5_3LiftBase.arg_lifts_eqOn hS (f := q) (a := fun s => N s - θ) (b := fun s => arg (q s))
    (hN.sub continuousOn_const) hqc ha (fun s hs => N6_4.argOf_arg (hne s hs)) h0 hN0

/-- A lift of a function with positive real part stays in the principal window. -/
theorem lift_stays {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsPreconnected S)
    {L : E → ℝ} {F : E → ℂ} (hL : ContinuousOn L S) (ha : ∀ s ∈ S, ArgOf (L s) (F s))
    (hre : ∀ s ∈ S, 0 < (F s).re) {s₀ : E} (h0 : s₀ ∈ S) (hL0 : |L s₀| < π / 2) {s : E}
    (hs : s ∈ S) : |L s| < π / 2 := by
  have key : ∀ t ∈ S, Real.cos (L t) ≠ 0 := fun t ht hc => by
    have h1 := re_of_argOf (ha t ht)
    rw [hc, mul_zero] at h1
    exact (hre t ht).ne' h1
  by_contra hcon
  rw [not_lt] at hcon
  rw [abs_lt] at hL0
  rcases le_abs.1 hcon with h | h
  · obtain ⟨t, ht, he⟩ := hS.intermediate_value h0 hs hL
      (show π / 2 ∈ Icc (L s₀) (L s) from ⟨hL0.2.le, h⟩)
    exact key t ht (by rw [he]; exact Real.cos_pi_div_two)
  · obtain ⟨t, ht, he⟩ := hS.intermediate_value hs h0 hL
      (show -(π / 2) ∈ Icc (L s) (L s₀) from ⟨by linarith, hL0.1.le⟩)
    exact key t ht (by rw [he, Real.cos_neg]; exact Real.cos_pi_div_two)

/-! ### Divided differences -/

theorem re_dd_pos_of_convex {g : ℂ → ℂ} {D : Set ℂ} (hD : Convex ℝ D) (hDH : D ⊆ QuantumZipper.H)
    (hg : DifferentiableOn ℂ g QuantumZipper.H) (h : ∀ z ∈ D, 0 < (deriv g z).re) {z w : ℂ}
    (hz : z ∈ D) (hw : w ∈ D) : 0 < (dd g z w).re := by
  rcases eq_or_ne z w with rfl | hne
  · rw [N27_4LandingAngle.dd_self]; exact h z hz
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
  set p : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z) with hp
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ D := fun t ht => by
    have := hD.add_smul_sub_mem hz hw ht
    simpa [hp, Complex.real_smul] using this
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => (g (p t) / (w - z)).re) ((deriv g (p t)).re) t := by
    intro t ht
    have h1 : HasDerivAt p (w - z) t := by
      have := ((hasDerivAt_id t).ofReal_comp.mul_const (w - z)).const_add z
      simpa [hp] using this
    have h2 : HasDerivAt g (deriv g (p t)) (p t) :=
      (hg.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hDH (hmem t ht)))).hasDerivAt
    have h3 := (HasDerivAt.comp (h₂ := g) t h2 h1).div_const (w - z)
    rw [mul_div_assoc, div_self hwz, mul_one] at h3
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun t => (g (p t) / (w - z)).re)
    (fun t => (deriv g (p t)).re) one_pos
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have h4 := h _ (hmem c (Ioo_subset_Icc_self hc))
  rw [he] at h4
  simp only [sub_zero, div_one] at h4
  have e1 : p 1 = w := by simp [hp]
  have e0 : p 0 = z := by simp [hp]
  rw [e1, e0, ← Complex.sub_re, ← sub_div, ← dd_of_ne' hne] at h4
  exact h4

theorem re_dd_pos_of_far {g : ℂ → ℂ} {l C : ℝ} {μ z w : ℂ} (hl : 0 < l)
    (hz : ‖g z - ((l : ℂ) * z + μ)‖ ≤ C) (hw : ‖g w - ((l : ℂ) * w + μ)‖ ≤ C)
    (h : 2 * C / l < ‖z - w‖) : 0 < (dd g z w).re := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hz
  have hpos : 0 < ‖z - w‖ := lt_of_le_of_lt (by positivity) h
  have hne : z - w ≠ 0 := norm_pos_iff.1 hpos
  set e : ℂ := ((g z - ((l : ℂ) * z + μ)) - (g w - ((l : ℂ) * w + μ))) / (z - w) with he
  have h1 : dd g z w = (l : ℂ) + e := by
    rw [N27_4LandingAngle.dd_of_ne (sub_ne_zero.1 hne), he]
    field_simp
    ring
  have h2 : ‖e‖ < l := by
    rw [he, norm_div, div_lt_iff₀ hpos]
    refine ((norm_sub_le _ _).trans (add_le_add hz hw)).trans_lt ?_
    rw [div_lt_iff₀ hl] at h
    linarith
  have h3 := (abs_le.1 (Complex.abs_re_le_norm e)).1
  rw [h1, Complex.add_re, Complex.ofReal_re]
  linarith

/-- The diagonal lift of the corridor chart is small at a far contact. -/
theorem lift_dd_bound {f : ℂ → ℂ} {a₀ : ℂ → ℝ} {Lf : ℂ × ℂ → ℝ} {b : ℝ → ℂ} {l R₀ C R₁ : ℝ}
    {μ : ℂ} (hfd : DifferentiableOn ℂ f QuantumZipper.H) (ha₀ : Lift QuantumZipper.H f a₀)
    (hL : DiagLift (QuantumZipper.H ×ˢ QuantumZipper.H) QuantumZipper.H f a₀ Lf) (hl : 0 < l)
    (hfar : ∀ w ∈ QuantumZipper.H, R₀ < ‖w‖ → ‖f w - ((l : ℂ) * w + μ)‖ ≤ C)
    (hsmall : ∀ w ∈ QuantumZipper.H, R₁ < w.im → |a₀ w| < π / 2)
    (hbH : ∀ v ∈ Ioo (0 : ℝ) 1, b v ∈ QuantumZipper.H)
    (hb : Tendsto (fun v => ‖b v‖) (𝓝[<] 1) atTop) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝[<] (1 : ℝ), |Lf (b u, b v)| < π / 2 := by
  have convH : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
  set y₀ : ℝ := max (R₁ + 1) 1 with hy₀
  have hy1 : 1 ≤ y₀ := le_max_right _ _
  have hyR : R₁ + 1 ≤ y₀ := le_max_left _ _
  have hy0 : 0 < y₀ := lt_of_lt_of_le one_pos hy1
  set z₁ : ℂ := (y₀ : ℂ) * I with hz₁
  have hz₁im : z₁.im = y₀ := by simp [hz₁]
  have hz₁n : ‖z₁‖ = y₀ := by simp [hz₁, abs_of_pos hy0]
  have hz₁H : z₁ ∈ QuantumZipper.H := by
    change 0 < z₁.im
    rw [hz₁im]; exact hy0
  set K : Set ℂ := segment ℝ z₁ (b u) with hK
  have hKH : K ⊆ QuantumZipper.H := convH.segment_subset hz₁H (hbH u hu)
  have hKc : IsCompact K := by
    rw [hK, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨C₁, hC₁⟩ := hKc.exists_bound_of_continuousOn
    (f := fun z => f z - ((l : ℂ) * z + μ))
    ((hfd.continuousOn.mono hKH).sub (by fun_prop))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  set C₂ : ℝ := max (max C C₁) 0 with hC₂
  have hC20 : 0 ≤ C₂ := le_max_right _ _
  have hCC : C ≤ C₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hC12 : C₁ ≤ C₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hdiv : 0 ≤ 2 * C₂ / l := by positivity
  set T : ℝ := |R₀| + |R₁| + |M| + y₀ + 2 * C₂ / l with hT
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num), hb.eventually_gt_atTop T]
    with v hv hr
  set r : ℝ := ‖b v‖ with hrdef
  have h0R := le_abs_self R₀
  have h1R := le_abs_self R₁
  have hMa := le_abs_self M
  have a1 := abs_nonneg R₀
  have a2 := abs_nonneg R₁
  have a3 := abs_nonneg M
  have hrR₀ : R₀ < r := by linarith
  have hrR₁ : max R₁ 0 < r := max_lt (by linarith) (by linarith)
  have hry : y₀ + 2 * C₂ / l < r := by linarith
  have hrM : M + 2 * C₂ / l < r := by linarith
  have hr0 : 0 < r := by linarith
  have hfarC : ∀ w ∈ QuantumZipper.H, R₀ < ‖w‖ → ‖f w - ((l : ℂ) * w + μ)‖ ≤ C₂ :=
    fun w hw h => (hfar w hw h).trans hCC
  have hKC : ∀ z ∈ K, ‖f z - ((l : ℂ) * z + μ)‖ ≤ C₂ := fun z hz => (hC₁ z hz).trans hC12
  -- high up both points
  set Hi : Set ℂ := {z : ℂ | max R₁ 0 < z.im} with hHi
  have hHiH : Hi ⊆ QuantumZipper.H := fun z hz => (le_max_right R₁ 0).trans_lt hz
  have hHic : Convex ℝ Hi := convex_halfSpace_im_gt _
  have hHid : ∀ z ∈ Hi, 0 < (deriv f z).re := fun z hz =>
    re_pos_of_argOf (ha₀.2 z (hHiH hz)) (hsmall z (hHiH hz) ((le_max_left R₁ 0).trans_lt hz))
  have hz₁Hi : z₁ ∈ Hi := by
    change max R₁ 0 < z₁.im
    rw [hz₁im]
    exact max_lt (by linarith) hy0
  set w₁ : ℂ := (r : ℂ) * I with hw₁
  have hw₁Hi : w₁ ∈ Hi := by
    change max R₁ 0 < w₁.im
    have : w₁.im = r := by simp [hw₁]
    rw [this]; exact hrR₁
  have h1 : |Lf (z₁, w₁)| < π / 2 := by
    refine lift_stays (hHic.prod hHic).isPreconnected (L := Lf) (F := fun p => dd f p.1 p.2)
      (hL.cont.mono (prod_mono hHiH hHiH)) (fun p hp => hL.arg p (prod_mono hHiH hHiH hp))
      (fun p hp => re_dd_pos_of_convex hHic hHiH hfd hHid hp.1 hp.2) (s₀ := (z₁, z₁))
      ⟨hz₁Hi, hz₁Hi⟩ ?_ (s := (z₁, w₁)) ⟨hz₁Hi, hw₁Hi⟩
    rw [hL.diag z₁ hz₁H]
    exact hsmall z₁ hz₁H (by rw [hz₁im]; linarith)
  -- along the circle of radius `r`
  have h2 : |Lf (z₁, b v)| < π / 2 := by
    set c : ℝ → ℂ := fun θ => (r : ℂ) * cexp ((θ : ℂ) * I) with hc
    set J : Set ℝ := uIcc (π / 2) (arg (b v)) with hJ
    have hJs : J ⊆ Ioo 0 π := ordConnected_Ioo.uIcc_subset
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (arg_mem_of_mem_H (hbH v hv))
    have hcH : ∀ θ ∈ J, c θ ∈ QuantumZipper.H := fun θ hθ => by
      change 0 < (c θ).im
      rw [hc]
      simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_pos hr0 (Real.sin_pos_of_mem_Ioo (hJs hθ))
    have hcn : ∀ θ, ‖c θ‖ = r := fun θ => by
      simp [hc, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0]
    have hc0 : c (π / 2) = w₁ := by
      rw [hc, hw₁]
      simp only []
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    have hc1 : c (arg (b v)) = b v := Complex.norm_mul_exp_arg_mul_I (b v)
    set S : Set (ℂ × ℂ) := (fun θ => (z₁, c θ)) '' J with hS
    have hSsub : S ⊆ QuantumZipper.H ×ˢ QuantumZipper.H := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨hz₁H, hcH θ hθ⟩
    have hSc : IsPreconnected S :=
      isPreconnected_uIcc.image _ (by rw [hc]; fun_prop)
    have hSre : ∀ p ∈ S, 0 < (dd f p.1 p.2).re := by
      rintro _ ⟨θ, hθ, rfl⟩
      refine re_dd_pos_of_far hl (hKC z₁ (left_mem_segment _ _ _))
        (hfarC _ (hcH θ hθ) (by rw [hcn]; exact hrR₀)) ?_
      have := norm_sub_norm_le (c θ) z₁
      rw [hcn, hz₁n, norm_sub_rev] at this
      linarith
    have := lift_stays hSc (L := Lf) (F := fun p => dd f p.1 p.2) (hL.cont.mono hSsub)
      (fun p hp => hL.arg p (hSsub hp)) hSre (s₀ := (z₁, c (π / 2)))
      ⟨π / 2, left_mem_uIcc, rfl⟩ (by rw [hc0]; exact h1) (s := (z₁, c (arg (b v))))
      ⟨_, right_mem_uIcc, rfl⟩
    rwa [hc1] at this
  -- back to the fixed point
  set S : Set (ℂ × ℂ) := (fun z => (z, b v)) '' K with hS
  have hSsub : S ⊆ QuantumZipper.H ×ˢ QuantumZipper.H := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hKH hz, hbH v hv⟩
  have hSc : IsPreconnected S :=
    (convex_segment z₁ (b u)).isPreconnected.image _ (by fun_prop)
  have hSre : ∀ p ∈ S, 0 < (dd f p.1 p.2).re := by
    rintro _ ⟨z, hz, rfl⟩
    refine re_dd_pos_of_far hl (hKC z hz) (hfarC _ (hbH v hv) hrR₀) ?_
    have := norm_sub_norm_le (b v) z
    rw [norm_sub_rev] at this
    have h5 := hM z hz
    linarith
  exact lift_stays hSc (L := Lf) (F := fun p => dd f p.1 p.2) (hL.cont.mono hSsub)
    (fun p hp => hL.arg p (hSsub hp)) hSre (s₀ := (z₁, b v))
    ⟨z₁, left_mem_segment _ _ _, rfl⟩ h2 (s := (b u, b v)) ⟨_, right_mem_segment _ _ _, rfl⟩

theorem far_of_proper {P : ℂ → ℂ}
    (h : Tendsto P (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (cocompact ℂ)) (N : ℝ) :
    ∃ R, ∀ w ∈ QuantumZipper.Hbar, R ≤ ‖w‖ → N < ‖P w‖ := by
  have h1 : ∀ᶠ w in cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar, N < ‖P w‖ :=
    (tendsto_norm_cocompact_atTop.comp h).eventually_gt_atTop N
  rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop,
    eventually_comap, eventually_atTop] at h1
  obtain ⟨R, hR⟩ := h1
  exact ⟨R, fun w hw hn => hR ‖w‖ hn w rfl hw⟩

/-- The lift of the cut map at a far point is pinned by its angle near one real point. -/
theorem lift_dd_far {P : ℂ → ℂ} {α : ℂ → ℝ} {LP : ℂ × ℂ → ℝ} {x : ℝ}
    (hPc : ContinuousOn P QuantumZipper.Hbar) (hPd : DifferentiableOn ℂ P QuantumZipper.H)
    (hα : Lift QuantumZipper.H P α) (hPH : MapsTo P QuantumZipper.H QuantumZipper.H)
    (hPinj : InjOn P QuantumZipper.H) (hLPd : ∀ z ∈ QuantumZipper.H, LP (z, z) = α z)
    (hLPc : ContinuousOn LP (QuantumZipper.H ×ˢ QuantumZipper.H))
    (hLPa : ∀ p ∈ QuantumZipper.H ×ˢ QuantumZipper.H, ArgOf (LP p) (dd P p.1 p.2))
    (hproper : Tendsto P (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (cocompact ℂ))
    (hx : (P x).im = 0) (hsmall : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), |α z| < π / 2)
    (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ z ∈ QuantumZipper.H, ‖z‖ ≤ ρ → ∀ w ∈ QuantumZipper.H, R < ‖w‖ →
      |LP (z, w) - (arg (P w - P x) - arg (w - x))| ≤ ε := by
  have convH : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
  have hxbar : (x : ℂ) ∈ QuantumZipper.Hbar := by
    change 0 ≤ (x : ℂ).im
    simp
  have hI : (I : ℂ) ∈ QuantumZipper.H := by
    change 0 < (I : ℂ).im
    simp
  set S : Set ℂ := insert (x : ℂ) QuantumZipper.H with hSdef
  have hSbar : S ⊆ QuantumZipper.Hbar :=
    insert_subset hxbar QuantumZipper.H_subset_Hbar
  have hSc : Convex ℝ S := by
    refine convex_iff_forall_pos.2 fun p hp q hq a c ha hc hac => ?_
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · left
      rw [← add_smul, hac, one_smul]
    · right
      have hq' : 0 < q.im := hq
      change 0 < (a • (x : ℂ) + c • q).im
      simpa using mul_pos hc hq'
    · right
      have hp' : 0 < p.im := hp
      change 0 < (a • p + c • (x : ℂ)).im
      simpa using mul_pos ha hp'
    · exact Or.inr (convH hp hq ha.le hc.le hac)
  have hxne : ∀ w ∈ QuantumZipper.H, (x : ℂ) ≠ w := fun w hw h => by
    have hw' : 0 < w.im := hw
    rw [← h] at hw'
    simp at hw'
  have hPxne : ∀ w ∈ QuantumZipper.H, P x ≠ P w := fun w hw h => by
    have h1 : 0 < (P w).im := hPH hw
    rw [← h, hx] at h1
    exact lt_irrefl _ h1
  have hddc : ContinuousOn (fun p : ℂ × ℂ => dd P p.1 p.2) (S ×ˢ QuantumZipper.H) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rcases hz with rfl | hz
    · have hne : (x : ℂ) ≠ w := hxne w hw
      have hev : (fun p : ℂ × ℂ => dd P p.1 p.2) =ᶠ[𝓝[S ×ˢ QuantumZipper.H] ((x : ℂ), w)]
          fun p => (P p.1 - P p.2) / (p.1 - p.2) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show ((x : ℂ), w) ∈ {p : ℂ × ℂ | p.1 ≠ p.2} from hne))] with p hp
        exact N27_4LandingAngle.dd_of_ne hp
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (N27_4LandingAngle.dd_of_ne hne)
      have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => P p.1) (S ×ˢ QuantumZipper.H) ((x : ℂ), w) :=
        ContinuousWithinAt.comp (g := P) (f := Prod.fst) (t := QuantumZipper.Hbar) (hPc _ hxbar)
          continuous_fst.continuousWithinAt fun p hp => hSbar hp.1
      have h2 : ContinuousWithinAt (fun p : ℂ × ℂ => P p.2) (S ×ˢ QuantumZipper.H) ((x : ℂ), w) :=
        ContinuousWithinAt.comp (g := P) (f := Prod.snd) (t := QuantumZipper.Hbar)
          (hPc _ (QuantumZipper.H_subset_Hbar hw)) continuous_snd.continuousWithinAt
          fun p hp => QuantumZipper.H_subset_Hbar hp.2
      exact (h1.sub h2).div (continuous_fst.sub continuous_snd).continuousWithinAt
        (sub_ne_zero.2 hne)
    · exact ((N4_2.continuousOn_dd QuantumZipper.isOpen_H hPd).continuousAt
        ((QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H).mem_nhds
          ⟨hz, hw⟩)).continuousWithinAt
  have hddne : ∀ p ∈ S ×ˢ QuantumZipper.H, dd P p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    change dd P z w ≠ 0
    rcases hz with rfl | hz
    · rw [N27_4LandingAngle.dd_of_ne (hxne w hw)]
      exact div_ne_zero (sub_ne_zero.2 (hPxne w hw)) (sub_ne_zero.2 (hxne w hw))
    · rcases eq_or_ne z w with rfl | h
      · rw [N27_4LandingAngle.dd_self]; exact (hα.2 z hz).1
      · rw [N27_4LandingAngle.dd_of_ne h]
        exact div_ne_zero (sub_ne_zero.2 fun e => h (hPinj hz hw e)) (sub_ne_zero.2 h)
  have hcmem : ((I : ℂ), (I : ℂ)) ∈ S ×ˢ QuantumZipper.H := ⟨mem_insert_of_mem _ hI, hI⟩
  obtain ⟨L, hLc, hLa, hLI⟩ := exists_lift ((hSc.prod convH).starConvex hcmem) hcmem
    (q := fun p : ℂ × ℂ => dd P p.1 p.2) hddc hddne (θ := α I)
    (by change ArgOf (α I) (dd P I I); rw [N27_4LandingAngle.dd_self]; exact hα.2 I hI)
  have hHS : QuantumZipper.H ×ˢ QuantumZipper.H ⊆ S ×ˢ QuantumZipper.H :=
    prod_mono (subset_insert _ _) Subset.rfl
  have hLLP : EqOn L LP (QuantumZipper.H ×ˢ QuantumZipper.H) :=
    N5_3LiftBase.arg_lifts_eqOn (convH.prod convH).isPreconnected
      (f := fun p : ℂ × ℂ => dd P p.1 p.2) (hLc.mono hHS) hLPc (fun p hp => hLa p (hHS hp)) hLPa
      (z₀ := ((I : ℂ), (I : ℂ))) ⟨hI, hI⟩ (by rw [hLI, hLPd I hI])
  -- near the real point
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhdsWithin_iff.1 hsmall
  set D : Set ℂ := ball (x : ℂ) r ∩ QuantumZipper.H with hD
  have hDc : Convex ℝ D := (convex_ball _ _).inter convH
  have hDH : D ⊆ QuantumZipper.H := inter_subset_right
  have hstep : ∀ t : ℝ, 0 < t → t < r → (x : ℂ) + (t : ℂ) * I ∈ D := fun t ht htr => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [abs_of_pos ht] using htr
    · change 0 < ((x : ℂ) + (t : ℂ) * I).im
      simpa using ht
  set z₁ : ℂ := (x : ℂ) + ((r / 2 : ℝ) : ℂ) * I with hz₁
  have hz₁D : z₁ ∈ D := hstep _ (by linarith) (by linarith)
  have hz₁H : z₁ ∈ QuantumZipper.H := hDH hz₁D
  have hDd : ∀ z ∈ D, 0 < (deriv P z).re := fun z hz =>
    re_pos_of_argOf (hα.2 z (hDH hz)) (hrD hz)
  have hDsmall : ∀ z ∈ D, |LP (z, z₁)| < π / 2 := fun z hz => by
    refine lift_stays (hDc.prod hDc).isPreconnected (L := LP) (F := fun p => dd P p.1 p.2)
      (hLPc.mono (prod_mono hDH hDH)) (fun p hp => hLPa p (prod_mono hDH hDH hp))
      (fun p hp => re_dd_pos_of_convex hDc hDH hPd hDd hp.1 hp.2) (s₀ := (z₁, z₁))
      ⟨hz₁D, hz₁D⟩ ?_ (s := (z, z₁)) ⟨hz, hz₁D⟩
    rw [hLPd z₁ hz₁H]
    exact hrD hz₁D
  set Φ : ℂ → ℝ := fun w => arg (P w - P x) - arg (w - x) with hΦ
  have hPm : ∀ w ∈ QuantumZipper.H, P w - P x ∈ QuantumZipper.H := fun w hw => by
    have h1 : 0 < (P w).im := hPH hw
    change 0 < (P w - P x).im
    rwa [Complex.sub_im, hx, sub_zero]
  have hwm : ∀ w ∈ QuantumZipper.H, w - x ∈ QuantumZipper.H := fun w hw => by
    have h1 : 0 < w.im := hw
    change 0 < (w - x).im
    simpa using h1
  have hΦa : ∀ w ∈ QuantumZipper.H, ArgOf (Φ w) (dd P x w) := fun w hw => by
    rw [dd_of_ne' (hxne w hw)]
    refine argOf_sub_div (N6_4.argOf_arg ?_) (N6_4.argOf_arg ?_)
    · exact sub_ne_zero.2 (hPxne w hw).symm
    · exact sub_ne_zero.2 (hxne w hw).symm
  have hΦc : ContinuousOn Φ QuantumZipper.H := by
    intro w hw
    have h1 : ContinuousWithinAt (fun w => arg (P w - P x)) QuantumZipper.H w := by
      have h2 : 0 < (P w - P x).im := hPm w hw
      exact (continuousAt_arg (Or.inr h2.ne')).comp_continuousWithinAt
        (f := fun w : ℂ => P w - P x) ((hPd.continuousOn w hw).sub continuousWithinAt_const)
    have h3 : ContinuousWithinAt (fun w : ℂ => arg (w - x)) QuantumZipper.H w := by
      have h2 : 0 < (w - x).im := hwm w hw
      exact (continuousAt_arg (Or.inr h2.ne')).comp_continuousWithinAt
        (f := fun w : ℂ => w - x) (continuousWithinAt_id.sub continuousWithinAt_const)
    exact h1.sub h3
  have hLxc : ContinuousOn (fun w => L ((x : ℂ), w)) QuantumZipper.H :=
    hLc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun w hw => ⟨mem_insert _ _, hw⟩
  have hLxa : ∀ w ∈ QuantumZipper.H, ArgOf (L ((x : ℂ), w)) (dd P x w) := fun w hw =>
    hLa ((x : ℂ), w) ⟨mem_insert _ _, hw⟩
  have hbd : |L ((x : ℂ), z₁)| ≤ π / 2 := by
    have : (𝓝[D] (x : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun e he => ?_)
      have hm : 0 < min e r / 2 := half_pos (lt_min he hr)
      have h1 : min e r / 2 < r := by linarith [min_le_right e r]
      have h2 : min e r / 2 < e := by linarith [min_le_left e r]
      refine ⟨_, hstep _ hm h1, ?_⟩
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hm.le]
      exact h2
    have htend : Tendsto (fun z => L (z, z₁)) (𝓝[D] (x : ℂ)) (𝓝 (L ((x : ℂ), z₁))) := by
      refine (hLc ((x : ℂ), z₁) ⟨mem_insert _ _, hz₁H⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
          ⟨mem_insert_of_mem _ (hDH hz), hz₁H⟩⟩)
      exact ((continuous_id.prodMk continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend.abs (eventually_nhdsWithin_of_forall fun z hz => ?_)
    rw [hLLP ⟨hDH hz, hz₁H⟩]
    exact (hDsmall z hz).le
  have hLx : EqOn (fun w => L ((x : ℂ), w)) Φ QuantumZipper.H := by
    obtain ⟨k, hk⟩ := exists_int_of_argOf (hLxa z₁ hz₁H) (hΦa z₁ hz₁H)
    have hΦb : |Φ z₁| < π := by
      have h1 := arg_mem_of_mem_H (hPm z₁ hz₁H)
      have h2 := arg_mem_of_mem_H (hwm z₁ hz₁H)
      rw [hΦ, abs_lt]
      constructor <;> simp only [] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ) * (2 * π)| < 1 * (2 * π) := by
        rw [show (k : ℝ) * (2 * π) = L ((x : ℂ), z₁) - Φ z₁ by linarith]
        refine (abs_sub _ _).trans_lt ?_
        linarith [Real.pi_pos]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
      have h2 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    exact N5_3LiftBase.arg_lifts_eqOn convH.isPreconnected (f := fun w => dd P x w) hLxc hΦc
      hLxa hΦa (z₀ := z₁) hz₁H (by rw [hk, hk0]; simp)
  -- far from the compact set
  set ρ' : ℝ := max ρ |x| with hρ'
  have hρ0 : 0 ≤ ρ' := (abs_nonneg x).trans (le_max_right _ _)
  have hKc : IsCompact (closedBall (0 : ℂ) ρ' ∩ QuantumZipper.Hbar) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn (f := fun z => P z - P x)
    ((hPc.mono inter_subset_right).sub continuousOn_const)
  set M₁' : ℝ := max M₁ 0 with hM₁'
  have hM₁0 : 0 ≤ M₁' := le_max_right _ _
  set M₂ : ℝ := ρ' + |x| with hM₂
  have hM₂0 : 0 ≤ M₂ := add_nonneg hρ0 (abs_nonneg x)
  obtain ⟨δ, hδ, hδ1, harg⟩ := exists_arg_near_one hε
  have hd1 : 0 ≤ 4 * M₁' / δ := by positivity
  have hd2 : 0 ≤ 4 * M₂ / δ := by positivity
  obtain ⟨R₁, hR₁⟩ := far_of_proper hproper (‖P x‖ + 4 * M₁' / δ + 1)
  refine ⟨max R₁ (|x| + 4 * M₂ / δ + 1), fun z hz hzρ w hw hR => ?_⟩
  have hPw : 4 * M₁' / δ + 1 < ‖P w - P x‖ := by
    have h1 := hR₁ w (QuantumZipper.H_subset_Hbar hw) ((le_max_left _ _).trans hR.le)
    have h2 := norm_sub_norm_le (P w) (P x)
    linarith
  have hwx : 4 * M₂ / δ + 1 < ‖w - x‖ := by
    have h1 := (le_max_right _ _).trans_lt hR
    have h2 := norm_sub_norm_le w (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  have hPw0 : P w - P x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hwx0 : w - x ≠ 0 := norm_pos_iff.1 (by linarith)
  set K : Set ℂ := segment ℝ (x : ℂ) z with hK
  have hKS : K ⊆ S := hSc.segment_subset (mem_insert _ _) (mem_insert_of_mem _ hz)
  have hKB : K ⊆ closedBall (0 : ℂ) ρ' := by
    refine (convex_closedBall _ _).segment_subset ?_ ?_
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact le_max_right _ _
    · rw [mem_closedBall_zero_iff]
      exact hzρ.trans (le_max_left _ _)
  set q : ℂ → ℂ := fun z' => (1 - (P z' - P x) / (P w - P x)) / (1 - (z' - x) / (w - x)) with hq
  have hsm : ∀ (N D : ℂ) (M : ℝ), 0 ≤ M → ‖N‖ ≤ M → 4 * M / δ + 1 < ‖D‖ → ‖N / D‖ ≤ δ / 4 := by
    intro N D M hM0 hN hD'
    have h0 : 0 ≤ 4 * M / δ := by positivity
    have hDpos : 0 < ‖D‖ := by linarith
    rw [norm_div, div_le_iff₀ hDpos]
    have h1 : 4 * M / δ < ‖D‖ := by linarith
    rw [div_lt_iff₀ hδ] at h1
    nlinarith
  have hqK : ∀ z' ∈ K, ‖q z' - 1‖ < δ ∧ 1 - (z' - x) / (w - x) ≠ 0 ∧
      1 - (P z' - P x) / (P w - P x) ≠ 0 := by
    intro z' hz'
    have ha : ‖(P z' - P x) / (P w - P x)‖ ≤ δ / 4 :=
      hsm _ _ M₁' hM₁0 ((hM₁ z' ⟨hKB hz', hSbar (hKS hz')⟩).trans (le_max_left _ _)) hPw
    have hc : ‖(z' - x) / (w - x)‖ ≤ δ / 4 := by
      refine hsm _ _ M₂ hM₂0 ((norm_sub_le _ _).trans ?_) hwx
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mem_closedBall_zero_iff.1 (hKB hz')) le_rfl
    set a : ℂ := (P z' - P x) / (P w - P x) with haa
    set c : ℂ := (z' - x) / (w - x) with hcc
    have h1c : 3 / 4 ≤ ‖1 - c‖ := by
      have := norm_sub_norm_le (1 : ℂ) c
      rw [norm_one] at this
      linarith
    have h1a : 3 / 4 ≤ ‖1 - a‖ := by
      have := norm_sub_norm_le (1 : ℂ) a
      rw [norm_one] at this
      linarith
    have h1c0 : 1 - c ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨?_, h1c0, norm_pos_iff.1 (by linarith)⟩
    have he : q z' - 1 = (c - a) / (1 - c) := by
      change (1 - a) / (1 - c) - 1 = (c - a) / (1 - c)
      rw [div_sub_one h1c0]
      congr 1
      ring
    rw [he, norm_div, div_lt_iff₀ (by linarith : (0 : ℝ) < ‖1 - c‖)]
    have h2 := (norm_sub_le c a).trans (add_le_add hc ha)
    nlinarith
  have hqc : ContinuousOn q K := by
    have hPK : ContinuousOn P K := hPc.mono (hKS.trans hSbar)
    refine ContinuousOn.div ?_ ?_ fun z' hz' => (hqK z' hz').2.1
    · exact continuousOn_const.sub ((hPK.sub continuousOn_const).div_const _)
    · exact continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).div_const _)
  have hNc : ContinuousOn (fun z' => L (z', w)) K :=
    hLc.comp (continuous_id.prodMk continuous_const).continuousOn fun z' hz' => ⟨hKS hz', hw⟩
  have hNa : ∀ z' ∈ K, ArgOf (L (z', w) - Φ w) (q z') := by
    intro z' hz'
    have h1 := argOf_sub_div (hLa (z', w) ⟨hKS hz', hw⟩) (hΦa w hw)
    have hz'w : z' ≠ w := fun h => (hqK z' hz').2.1 (by rw [h, div_self hwx0, sub_self])
    have he : dd P z' w / dd P x w = q z' := by
      have hwz : w - z' ≠ 0 := sub_ne_zero.2 hz'w.symm
      rw [dd_of_ne' hz'w, dd_of_ne' (hxne w hw), hq]
      simp only []
      rw [one_sub_div hPw0, one_sub_div hwx0, sub_sub_sub_cancel_right,
        sub_sub_sub_cancel_right]
      field_simp
    change ArgOf (L (z', w) - Φ w) (dd P z' w / dd P x w) at h1
    rwa [he] at h1
  have hfin := lift_near_one (convex_segment (x : ℂ) z).isPreconnected (N := fun z' => L (z', w))
    (q := q) (θ := Φ w) hNc hqc (fun z' hz' => re_pos_of_near_one ((hqK z' hz').1.trans_le hδ1))
    hNa (s₀ := (x : ℂ)) (left_mem_segment _ _ _) (by
      have e1 : L ((x : ℂ), w) = Φ w := hLx hw
      have e2 : q x = 1 := by simp [hq]
      rw [e1, e2, arg_one, sub_self]) z (right_mem_segment _ _ _)
  have h2 := harg _ (hqK z (right_mem_segment _ _ _)).1
  rw [← hfin, hLLP ⟨hz, hw⟩] at h2
  exact h2.le

/-- A lifted secant from the start toward a far point is nearly its principal argument. -/
theorem secant_far {N : ℝ → ℝ} {γ : ℝ → ℂ} {c : ℂ} {s B δ ε : ℝ} (hs : 0 ≤ s)
    (hN : ContinuousOn N (Icc 0 s)) (hγ : ContinuousOn γ (Icc 0 s))
    (ha : ∀ t ∈ Icc 0 s, ArgOf (N t) (c - γ t)) (h0 : N 0 = arg c) (hγ0 : γ 0 = 0)
    (hB : ∀ t ∈ Icc 0 s, ‖γ t‖ ≤ B) (hδ : ∀ q : ℂ, ‖q - 1‖ < δ → |arg q| < ε) (hδ1 : δ ≤ 1)
    (hc : B < δ * ‖c‖) : |N s - arg c| < ε := by
  have h00 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h00)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hc
    linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  set q : ℝ → ℂ := fun t => (c - γ t) / c with hq
  have hq1 : ∀ t ∈ Icc 0 s, ‖q t - 1‖ < δ := fun t ht => by
    have he : q t - 1 = -γ t / c := by
      rw [hq]
      field_simp
      ring
    rw [he, norm_div, norm_neg, div_lt_iff₀ hcpos]
    exact (hB t ht).trans_lt hc
  have h := lift_near_one (convex_Icc (0 : ℝ) s).isPreconnected (N := N) (q := q) (θ := arg c) hN
    ((continuousOn_const.sub hγ).div_const _)
    (fun t ht => re_pos_of_near_one ((hq1 t ht).trans_le hδ1))
    (fun t ht => argOf_sub_div (ha t ht) (N6_4.argOf_arg hc0)) (s₀ := 0) h00
    (by
      have e : q 0 = 1 := by
        rw [hq]
        simp only [hγ0, sub_zero, div_self hc0]
      rw [h0, sub_self, e, arg_one]) s ⟨hs, le_rfl⟩
  rw [h]
  exact hδ _ (hq1 s ⟨hs, le_rfl⟩)

/-! ### The integer -/

/-- **H3d, integer zero.** The angle clause of the cut holds for the given lift of `f`. -/
theorem cutAngle_zero {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {α a₀ : ℂ → ℝ} {a b : ℝ → ℂ}
    {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} {A : ℝ → ℝ → ℝ} {x l R₀ C R₁ : ℝ} {μ : ℂ}
    (hc : PocketCut σ Q P f a b X φ s₁ t₀)
    (hPd : DifferentiableOn ℂ P QuantumZipper.H) (hα : Lift QuantumZipper.H P α)
    (hPH : MapsTo P QuantumZipper.H QuantumZipper.H) (hx : (P x).im = 0)
    (hsmall : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), |α z| < π / 2)
    (hfd : DifferentiableOn ℂ f QuantumZipper.H) (ha₀ : Lift QuantumZipper.H f a₀) (hl : 0 < l)
    (hfar : ∀ w ∈ QuantumZipper.H, R₀ < ‖w‖ → ‖f w - ((l : ℂ) * w + μ)‖ ≤ C)
    (hhigh : ∀ w ∈ QuantumZipper.H, R₁ < w.im → |a₀ w| < π / 2)
    (hA : liftedSecants (Ico (0 : ℝ) 1) b A) (hbc : ContinuousOn b (Ico 0 1)) (hb0 : b 0 = 0)
    (hbfar : Tendsto (fun v => ‖b v‖) (𝓝[<] 1) atTop)
    (hA0 : ∀ t ∈ Ioo (0 : ℝ) 1, A 0 t = (b t - b 0).arg) :
    CutAngle Q P f α a₀ b φ t₀ A := by
  obtain ⟨n, Lf, LP, M, hLf, hLPd, hid, hcut, hLPc, hLPa, hMc, hMa, hM0⟩ :=
    cutAngle_shift hc hPd hα hfd ha₀ hA
  suffices hn : n = 0 by
    have e : (fun z => a₀ z + (n : ℝ) * (2 * π)) = a₀ := by
      funext z
      simp [hn]
    rwa [e] at hcut
  have hηc : Continuous Q.η := by
    have h1 := hc.gen.1.2.1
    rw [hc.life] at h1
    simpa only [le_top, setOf_true, continuousOn_univ] using h1
  have hη0 : Q.η 0 = 0 := hc.gen.1.1
  have hηbar : ∀ t : ℝ≥0, Q.η t ∈ QuantumZipper.Hbar := fun t =>
    hc.gen.2.1 t (by rw [hc.life]; exact le_top)
  have hηinj : Function.Injective Q.η := fun s t hst =>
    hc.simple.1 (by rw [mem_setOf_eq, hc.life]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, hc.life]; exact ENNReal.coe_lt_top) hst
  set T : Set ℂ := QuantumZipper.H ∪ Complex.ofReal '' {x | 1 < σ * x} with hTdef
  have hmemT : ∀ r : ℝ≥0, 0 < r → Q.η r ∈ T := fun r hr => by
    rcases (show (0 : ℝ) ≤ (Q.η r).im from hηbar r).eq_or_lt with h | h
    · exact Or.inr ⟨(Q.η r).re, hc.hits r hr h.symm, Complex.ext (by simp) (by simp [← h])⟩
    · exact Or.inl h
  have ht0 := hc.t_mem.1
  have ht1 := hc.t_mem.2
  set u : ℝ := (t₀ + 1) / 2 with hudef
  have htu : t₀ < u := by rw [hudef]; linarith
  have hu1 : u < 1 := by rw [hudef]; linarith
  have hu0 : 0 < u := ht0.trans_lt htu
  have hφu : 0 < φ u := by
    have := hc.φ_mono ⟨le_rfl, ht1⟩ ⟨htu.le, hu1⟩ htu
    rwa [hc.φ_zero] at this
  set z : ℂ := Q.η (φ u) with hzdef
  have hzbar : z ∈ QuantumZipper.Hbar := hηbar _
  have hPmaps : MapsTo P QuantumZipper.Hbar QuantumZipper.Hbar := by
    have hcl : closure QuantumZipper.H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
    intro w hw
    have := hPH.closure_of_continuousOn (hcl ▸ hc.P_cont)
    rw [hcl] at this
    exact this hw
  have hHT : QuantumZipper.H ×ˢ QuantumZipper.H ⊆ {p : ℂ × ℂ | p.1 ∈ T ∧ p.2 ∈ T ∧
      (p.1 = p.2 → p.1 ∈ QuantumZipper.H)} := fun p hp => ⟨Or.inl hp.1, Or.inl hp.2, fun _ => hp.1⟩
  obtain ⟨R, hR⟩ := lift_dd_far (x := x) (LP := LP) hc.P_cont hPd hα hPH
    (hc.P_inj.mono subset_union_left) hLPd (hLPc.mono hHT) hLPa hc.P_proper hx hsmall (‖z‖ + 1)
    (ε := 1 / 10) (by norm_num)
  obtain ⟨δ, hδ, hδ1, harg⟩ := exists_arg_near_one (ε := 1 / 10) (by norm_num)
  set γ : ℝ → ℂ := fun r => Q.η r.toNNReal with hγdef
  have hγc : Continuous γ := hηc.comp continuous_real_toNNReal
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (φ u : ℝ))).exists_bound_of_continuousOn
    hγc.continuousOn
  have hsubu : Icc (0 : ℝ) u ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hu1⟩
  obtain ⟨Bb, hBb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u)).exists_bound_of_continuousOn
    (hbc.mono hsubu)
  set N : ℝ := |R| + 2 + |B| / δ + |x| / δ + |x| with hNdef
  have hKc : IsCompact (closedBall (0 : ℂ) N ∩ QuantumZipper.Hbar) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn (hc.P_cont.mono inter_subset_right)
  set T₀ : ℝ := |R₀| + (|M₁| + ‖μ‖ + |C|) / l + |Bb| / δ with hT₀
  have hLfev := lift_dd_bound hfd ha₀ hLf hl hfar hhigh hc.b_H hbfar ⟨hu0, hu1⟩
  have hev : ∀ᶠ v in 𝓝[<] (1 : ℝ), v ∈ Ioo u 1 ∧ T₀ < ‖b v‖ ∧ |Lf (b u, b v)| < π / 2 :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hu1) ((hbfar.eventually_gt_atTop T₀).and hLfev)
  obtain ⟨v, ⟨huv, hv1⟩, hbv, hLfv⟩ := hev.exists
  have htv : t₀ < v := htu.trans huv
  have hv0 : 0 < v := hu0.trans huv
  have a1 := abs_nonneg R
  have a2 := abs_nonneg x
  have a3 : 0 ≤ |B| / δ := by positivity
  have a4 : 0 ≤ |x| / δ := by positivity
  have a5 := abs_nonneg R₀
  have a6 : 0 ≤ (|M₁| + ‖μ‖ + |C|) / l := by positivity
  have a7 : 0 ≤ |Bb| / δ := by positivity
  set c : ℂ := Q.η (φ v) with hcdef
  have hcbar : c ∈ QuantumZipper.Hbar := hηbar _
  have hφuv : φ u < φ v := hc.φ_mono ⟨htu.le, hu1⟩ ⟨htv.le, hv1⟩ huv
  have hφv : 0 < φ v := hφu.trans hφuv
  have hPc : P c = f (b v) := (hc.φ_eq v ⟨htv, hv1⟩).symm
  have hPcbig : |M₁| < ‖P c‖ := by
    have h1 : R₀ < ‖b v‖ := by linarith [le_abs_self R₀]
    have h2 := hfar (b v) (hc.b_H v ⟨hv0, hv1⟩) h1
    have h3 : (|M₁| + ‖μ‖ + |C|) / l < ‖b v‖ := by linarith
    rw [div_lt_iff₀ hl] at h3
    have h4 := norm_sub_norm_le ((l : ℂ) * b v + μ) (f (b v))
    rw [norm_sub_rev] at h4
    have h5 := norm_sub_norm_le ((l : ℂ) * b v) (-μ)
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le] at h5
    rw [hPc]
    nlinarith [le_abs_self C]
  have hcbig : N < ‖c‖ := by
    by_contra hcon
    have h1 := hM₁ c ⟨mem_closedBall_zero_iff.2 (not_lt.1 hcon), hcbar⟩
    exact absurd (h1.trans (le_abs_self _)) (not_le.2 hPcbig)
  have hcR : R + 2 < ‖c‖ := by linarith [le_abs_self R]
  have hcB : B < δ * ‖c‖ := by
    have h1 : |B| / δ < ‖c‖ := by linarith
    rw [div_lt_iff₀ hδ, mul_comm] at h1
    exact (le_abs_self B).trans_lt h1
  have hcx : |x| < δ * ‖c‖ := by
    have h1 : |x| / δ < ‖c‖ := by linarith
    rwa [div_lt_iff₀ hδ, mul_comm] at h1
  have hcx' : |x| < ‖c‖ := hcx.trans_le (mul_le_of_le_one_left (norm_nonneg _) hδ1)
  -- the secant of the incoming curve
  have hAv : |A u v - arg (b v)| < 1 / 10 := by
    have hmem : ∀ t ∈ Icc (0 : ℝ) u, (t, v) ∈ secantDomain (Ico (0 : ℝ) 1) := fun t ht =>
      ⟨hsubu ht, ⟨hv0.le, hv1⟩, ht.2.trans_lt huv⟩
    refine secant_far (N := fun t => A t v) (γ := b) (c := b v) (s := u) (B := Bb) hu0.le
      (hA.1.comp (continuousOn_id.prodMk continuousOn_const) hmem) (hbc.mono hsubu)
      (fun t ht => hA.2 (t, v) (hmem t ht)) (by rw [hA0 v ⟨hv0, hv1⟩, hb0, sub_zero]) hb0 hBb
      harg hδ1 ?_
    have h1 : |Bb| / δ < ‖b v‖ := by linarith
    rw [div_lt_iff₀ hδ, mul_comm] at h1
    exact (le_abs_self Bb).trans_lt h1
  -- the secant of the curve of the cut stage
  have hMv : |M ((φ u : ℝ), (φ v : ℝ)) - arg c| < 1 / 10 := by
    have hmem : ∀ r ∈ Icc (0 : ℝ) (φ u), (r, (φ v : ℝ)) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2} :=
      fun r hr => ⟨hr.1, hr.2.trans_lt (by exact_mod_cast hφuv)⟩
    have hγv : γ (φ v) = c := by rw [hγdef, hcdef]; simp only [Real.toNNReal_coe]
    refine secant_far (N := fun r => M (r, (φ v : ℝ))) (γ := γ) (c := c) (s := (φ u : ℝ)) (B := B)
      (φ u).coe_nonneg (hMc.comp (continuousOn_id.prodMk continuousOn_const) hmem)
      hγc.continuousOn (fun r hr => ?_) ?_ (by simp [hγdef, hη0]) hB harg hδ1 hcB
    · have h1 := hMa (r, (φ v : ℝ)) (hmem r hr)
      rw [← hγv]
      exact h1
    · have h1 := hM0 (φ v : ℝ) (by exact_mod_cast hφv)
      rw [← hγv]
      exact h1
  -- the real base point
  have hXv : |arg (c - x) - arg c| < 1 / 10 := by
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c - (t : ℂ) * x ∈ Hbar \ {0} := by
      intro t ht
      refine ⟨?_, fun h => ?_⟩
      · change 0 ≤ (c - (t : ℂ) * x).im
        have : 0 ≤ c.im := hcbar
        simpa using this
      · have h1 : c = (t : ℂ) * x := sub_eq_zero.1 h
        have h2 : ‖c‖ ≤ |x| := by
          rw [h1, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
            Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        linarith
    have h := secant_far (N := fun t : ℝ => arg (c - (t : ℂ) * x)) (γ := fun t : ℝ => (t : ℂ) * x)
      (c := c) (s := 1) (B := |x|) zero_le_one
      (N27_4LandingAngle.continuousOn_arg.comp (by fun_prop) hmem) (by fun_prop)
      (fun t ht => N6_4.argOf_arg (hmem t ht).2) (by simp) (by simp)
      (fun t ht => by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2)
      harg hδ1 hcx
    simpa using h
  -- the lift of the cut map
  have hzc : z ≠ c := fun h => hφuv.ne (hηinj h)
  have hPx : P c ≠ P x := by
    intro h
    have h1 := hM₁ x ⟨mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, hNdef]
      linarith), by change 0 ≤ (x : ℂ).im; simp⟩
    rw [← h] at h1
    exact absurd (h1.trans (le_abs_self _)) (not_le.2 hPcbig)
  have hLPv : |LP (z, c) - (arg (P c - P x) - arg (c - x))| ≤ 1 / 10 := by
    set e : ℕ → ℂ := fun k => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I with he
    have he0 : Tendsto e atTop (𝓝 0) := by
      have h1 := ((continuous_ofReal.tendsto _).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const I
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using h1
    have heim : ∀ k, 0 < (e k).im := fun k => by
      have : (e k).im = 1 / ((k : ℝ) + 1) := by
        simp only [he, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rw [this]
      positivity
    have hen : ∀ k, ‖e k‖ ≤ 1 := fun k => by
      have h1 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      rw [he]
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1]
      rw [div_le_one (by positivity)]
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hH : ∀ w ∈ QuantumZipper.Hbar, ∀ k, w + e k ∈ QuantumZipper.H := fun w hw k => by
      have h1 : 0 ≤ w.im := hw
      change 0 < (w + e k).im
      rw [Complex.add_im]
      linarith [heim k]
    have htz : Tendsto (fun k => z + e k) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.add he0
    have htc : Tendsto (fun k => c + e k) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.add he0
    have hLPt : Tendsto (fun k => LP (z + e k, c + e k)) atTop (𝓝 (LP (z, c))) := by
      have hzc' : (z, c) ∈ {p : ℂ × ℂ | p.1 ∈ T ∧ p.2 ∈ T ∧ (p.1 = p.2 → p.1 ∈ QuantumZipper.H)} :=
        ⟨hmemT _ hφu, hmemT _ hφv, fun h => absurd h hzc⟩
      refine (hLPc _ hzc').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htz.prodMk_nhds htc,
        Eventually.of_forall fun k => hHT ⟨hH z hzbar k, hH c hcbar k⟩⟩)
    have hargt : ∀ (g : ℕ → ℂ) (w : ℂ), Tendsto g atTop (𝓝 w) → (∀ k, g k ∈ Hbar \ {0}) →
        w ∈ Hbar \ {0} → Tendsto (fun k => arg (g k)) atTop (𝓝 (arg w)) := fun g w hg hm hw =>
      (N27_4LandingAngle.continuousOn_arg w hw).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hg, Eventually.of_forall hm⟩)
    have hH0 : ∀ w ∈ QuantumZipper.H, w ∈ Hbar \ {0} := fun w hw => by
      have h1 : 0 < w.im := hw
      refine ⟨h1.le, fun h => ?_⟩
      rw [mem_singleton_iff] at h
      rw [h] at h1
      simp at h1
    have hPt : Tendsto (fun k => P (c + e k)) atTop (𝓝 (P c)) :=
      (hc.P_cont c hcbar).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨htc, Eventually.of_forall fun k => QuantumZipper.H_subset_Hbar (hH c hcbar k)⟩)
    have h1 : Tendsto (fun k => arg (P (c + e k) - P x)) atTop (𝓝 (arg (P c - P x))) := by
      refine hargt _ _ (hPt.sub_const _) (fun k => hH0 _ ?_) ⟨?_, sub_ne_zero.2 hPx⟩
      · have h2 : 0 < (P (c + e k)).im := hPH (hH c hcbar k)
        change 0 < (P (c + e k) - P x).im
        rwa [Complex.sub_im, hx, sub_zero]
      · have h2 : 0 ≤ (P c).im := hPmaps hcbar
        change 0 ≤ (P c - P x).im
        rwa [Complex.sub_im, hx, sub_zero]
    have h3 : Tendsto (fun k => arg (c + e k - x)) atTop (𝓝 (arg (c - x))) := by
      refine hargt _ _ (htc.sub_const _) (fun k => hH0 _ ?_) ⟨?_, fun h => ?_⟩
      · have h2 : 0 < (c + e k).im := hH c hcbar k
        change 0 < (c + e k - x).im
        rwa [Complex.sub_im, Complex.ofReal_im, sub_zero]
      · have h2 : 0 ≤ c.im := hcbar
        change 0 ≤ (c - x).im
        rwa [Complex.sub_im, Complex.ofReal_im, sub_zero]
      · have h2 : c = x := sub_eq_zero.1 h
        rw [h2, Complex.norm_real, Real.norm_eq_abs] at hcx'
        exact lt_irrefl _ hcx'
    refine le_of_tendsto (hLPt.sub (h1.sub h3)).abs (Eventually.of_forall fun k => ?_)
    refine hR _ (hH z hzbar k) ((norm_add_le _ _).trans (add_le_add le_rfl (hen k))) _
      (hH c hcbar k) ?_
    have h4 := norm_sub_norm_le c (-(e k))
    rw [sub_neg_eq_add, norm_neg] at h4
    linarith [hen k]
  -- less than one turn
  have hP1 : arg (P c - P x) ∈ Icc 0 π := by
    refine ⟨arg_nonneg_iff.2 ?_, arg_le_pi _⟩
    have h2 : 0 ≤ (P c).im := hPmaps hcbar
    rwa [Complex.sub_im, hx, sub_zero]
  have hB1 := arg_mem_of_mem_H (hc.b_H v ⟨hv0, hv1⟩)
  have h5 := (hid u v htu huv hv1).2.2
  have h6 : |(n : ℝ) * (2 * π)| < 1 * (2 * π) := by
    have e1 := abs_le.1 hLPv
    have e2 := abs_lt.1 hMv
    have e3 := abs_lt.1 hXv
    have e4 := abs_lt.1 hAv
    have e5 := abs_lt.1 hLfv
    have hπ := Real.pi_gt_three
    rw [abs_lt]
    constructor <;>
      linarith [hP1.1, hP1.2, hB1.1, hB1.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2,
        e5.1, e5.2]
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h6
  have h7 := lt_of_mul_lt_mul_right h6 Real.two_pi_pos.le
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)

/-! ### The two boundary facts -/

/-- A corridor chart whose mapped out form is affine is close to that affine map far out. -/
theorem chart_far {B : Set ℂ} (hB : InteractingSLE.IsHPHull B) {f : ℂ → ℂ} {l μ : ℝ} (hl : 0 < l)
    (hfd : DifferentiableOn ℂ f QuantumZipper.H)
    (hf : BijOn f QuantumZipper.H (QuantumZipper.H \ B))
    (heq : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (f w) = (l : ℂ) * w + (μ : ℂ)) :
    ∃ R, ∀ w ∈ QuantumZipper.H, R < ‖w‖ → ‖f w - ((l : ℂ) * w + (μ : ℂ))‖ ≤ 1 := by
  have hg := ConformalImage.isMapOut_mapOut hB
  have h0 : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 (QuantumZipper.H \ B),
      dist (ConformalImage.mapOut B z - z) 0 < 1 := Metric.tendsto_nhds.1 hg.2 1 one_pos
  rw [eventually_inf_principal, ← comap_norm_atTop, eventually_comap, eventually_atTop] at h0
  obtain ⟨M₀, hM₀⟩ := h0
  set M : ℝ := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hnear : ∀ z ∈ QuantumZipper.H \ B, M ≤ ‖z‖ → ‖ConformalImage.mapOut B z - z‖ ≤ 1 := by
    intro z hz hn
    have h1 := hM₀ ‖z‖ ((le_max_left _ _).trans hn) z rfl hz
    rw [dist_zero_right] at h1
    exact h1.le
  obtain ⟨rB, hrB⟩ := hB.2.1.subset_closedBall (0 : ℂ)
  set F : ℂ → ℂ := fun w => (l : ℂ) * w + (μ : ℂ) with hF
  set u : Set ℂ := (QuantumZipper.H ∩ f ⁻¹' {z | M < ‖z‖}) ∩ {w | M + 2 < ‖F w‖} with hu
  set D : Set ℂ := {w | w ∈ QuantumZipper.H ∧ M + 2 < ‖F w‖} with hD
  have huo : IsOpen u :=
    (hfd.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
      (isOpen_lt continuous_const continuous_norm)).inter
      (isOpen_lt continuous_const (by rw [hF]; fun_prop))
  have hFim : ∀ w, (F w).im = l * w.im := fun w => by simp [hF]
  have hDc : IsPreconnected D := by
    set h : ℝ × ℝ → ℂ := fun p => ((p.1 : ℂ) * cexp ((p.2 : ℂ) * I) - (μ : ℂ)) / (l : ℂ) with hh
    have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hFh : ∀ p, F (h p) = (p.1 : ℂ) * cexp ((p.2 : ℂ) * I) := fun p => by
      simp only [hF, hh]
      rw [mul_div_cancel₀ _ hl0, sub_add_cancel]
    have e : D = h '' (Ioi (M + 2) ×ˢ Ioo 0 π) := by
      apply Subset.antisymm
      · rintro w ⟨hw, hn⟩
        have hFH : F w ∈ QuantumZipper.H := by
          change 0 < (F w).im
          rw [hFim]
          exact mul_pos hl hw
        refine ⟨(‖F w‖, arg (F w)), ⟨hn, arg_mem_of_mem_H hFH⟩, ?_⟩
        simp only [hh]
        rw [Complex.norm_mul_exp_arg_mul_I, hF]
        simp only []
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hl0]
      · rintro _ ⟨⟨s, θ⟩, ⟨hs, hθ⟩, rfl⟩
        have hs0 : 0 < s := by
          have : M + 2 < s := hs
          linarith
        have h1 : 0 < (F (h (s, θ))).im := by
          rw [hFh]
          simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
          exact mul_pos hs0 (Real.sin_pos_of_mem_Ioo hθ)
        rw [hFim] at h1
        refine ⟨(pos_iff_pos_of_mul_pos h1).1 hl, ?_⟩
        rw [hFh, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hs0.le]
        exact hs
    rw [e]
    exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (by rw [hh]; fun_prop)
  have hclose : ∀ w ∈ u, ‖f w - F w‖ ≤ 1 := by
    rintro w ⟨⟨hw, hfw⟩, -⟩
    have h1 := hnear (f w) (hf.mapsTo hw) (le_of_lt hfw)
    rw [heq w hw, norm_sub_rev] at h1
    exact h1
  have hne : (D ∩ u).Nonempty := by
    set t : ℝ := max (M + 4) (|rB| + 1) with ht
    have ht4 : M + 4 ≤ t := le_max_left _ _
    have ht0 : 0 < t := by linarith
    set z : ℂ := (t : ℂ) * I with hz
    have hzn : ‖z‖ = t := by simp [hz, abs_of_pos ht0]
    have hzH : z ∈ QuantumZipper.H := by
      change 0 < z.im
      simpa [hz] using ht0
    have hzB : z ∉ B := fun h => by
      have h1 := hrB h
      rw [mem_closedBall_zero_iff, hzn] at h1
      linarith [le_abs_self rB, le_max_right (M + 4) (|rB| + 1)]
    obtain ⟨w, hw, hfw⟩ := hf.surjOn ⟨hzH, hzB⟩
    have h1 := hnear z ⟨hzH, hzB⟩ (by rw [hzn]; linarith)
    rw [← hfw, heq w hw, hfw] at h1
    have h2 : M + 2 < ‖F w‖ := by
      have h3 := norm_sub_norm_le z (F w)
      rw [norm_sub_rev] at h3
      change ‖F w - z‖ ≤ 1 at h1
      rw [hzn] at h3
      linarith
    have h4 : M < ‖f w‖ := by
      rw [hfw, hzn]
      linarith
    exact ⟨w, ⟨hw, h2⟩, ⟨hw, h4⟩, h2⟩
  have hsub : D ⊆ u := by
    refine hDc.subset_of_closure_inter_subset huo hne ?_
    rintro w ⟨hcl, hw, hn⟩
    have hle : ‖f w - F w‖ ≤ 1 := by
      by_contra hcon
      have hφ : ContinuousAt (fun w => ‖f w - F w‖) w :=
        ((hfd.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hw)).sub
          (by rw [hF]; fun_prop)).norm
      obtain ⟨w', h1, h2⟩ := mem_closure_iff_nhds.1 hcl _
        (hφ.preimage_mem_nhds (isOpen_Ioi.mem_nhds (not_le.1 hcon)))
      exact absurd (hclose w' h2) (not_le.2 h1)
    refine ⟨⟨hw, ?_⟩, hn⟩
    have h3 := norm_sub_norm_le (F w) (f w)
    rw [norm_sub_rev] at h3
    change M < ‖f w‖
    linarith
  refine ⟨(M + 2 + |μ|) / l, fun w hw h => hclose w (hsub ⟨hw, ?_⟩)⟩
  rw [div_lt_iff₀ hl] at h
  have h1 := norm_sub_norm_le ((l : ℂ) * w) (-(μ : ℂ))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hl.le, Real.norm_eq_abs] at h1
  change M + 2 < ‖(l : ℂ) * w + (μ : ℂ)‖
  nlinarith

/-- The angle of such a corridor chart is small high up. -/
theorem chart_high {B : Set ℂ} (hB : InteractingSLE.IsHPHull B) {f : ℂ → ℂ} {a₀ : ℂ → ℝ}
    {l μ R : ℝ} (hl : 0 < l)
    (hfar : ∀ w ∈ QuantumZipper.H, R < ‖w‖ → ‖f w - ((l : ℂ) * w + (μ : ℂ))‖ ≤ 1)
    (ha : ∀ w ∈ QuantumZipper.H, a₀ w = -(InteractingSLE.Restart.canonDerivLog B (f w)).im) :
    ∃ R₁, ∀ w ∈ QuantumZipper.H, R₁ < w.im → |a₀ w| < π / 2 := by
  set F : Filter ℂ := comap Complex.im atTop ⊓ 𝓟 QuantumZipper.H with hF
  have him : Tendsto (fun w => (f w).im) F atTop := by
    have h1 : Tendsto (fun w : ℂ => l * w.im + -1) F atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_comap.mono_left inf_le_left).const_mul_atTop hl)
    refine tendsto_atTop_mono' F ?_ h1
    have h2 : ∀ᶠ w in F, R < w.im :=
      (tendsto_comap.mono_left inf_le_left : Tendsto Complex.im F atTop).eventually_gt_atTop R
    have h3 : ∀ᶠ w in F, w ∈ QuantumZipper.H := mem_inf_of_right (mem_principal_self _)
    filter_upwards [h2, h3] with w hw hwH
    have h4 := hfar w hwH (hw.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm w)))
    have h5 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h4)).1
    have h6 : (f w - ((l : ℂ) * w + (μ : ℂ))).im = (f w).im - l * w.im := by simp
    linarith
  have h := tendsto_canonDerivLog_zero_of_im hB him
  have h1 : ∀ᶠ w in F, dist (InteractingSLE.Restart.canonDerivLog B (f w)) 0 < π / 2 :=
    Metric.tendsto_nhds.1 h _ (by positivity)
  rw [hF, eventually_inf_principal, eventually_comap, eventually_atTop] at h1
  obtain ⟨R₁, hR₁⟩ := h1
  refine ⟨R₁, fun w hw hR => ?_⟩
  have h2 := hR₁ w.im hR.le w rfl hw
  rw [dist_zero_right] at h2
  rw [ha w hw, abs_neg]
  exact (Complex.abs_im_le_norm _).trans_lt h2

/-- The cut map has a real point on the closed pocket near which its angle is small. -/
theorem cutMap_base {k b : ℝ} {e : Side} {p : Pocket} {A B Q : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) (hrH : Q.η r ∈ IGBlueprint.H) :
    ∃ x : ℝ, (cutMap p Q r (cutScale e.opp Q b r) x).im = 0 ∧
      ∀ᶠ z in 𝓝[IGBlueprint.H] (x : ℂ), |cutArg p Q r (cutScale e.opp Q b r) z| < π / 2 := by
  have hℓ : 0 < cutScale e.opp Q b r := (cutMap_facts h hr hrH).1
  set ℓ : ℝ := cutScale e.opp Q b r with hℓdef
  set σ : ℝ := e.sign with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσdef]; cases e <;> simp [Side.sign]
  have hσ2 : σ * σ = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
  set U : ℝ → ℝ := Q.toDrive.realDriver with hUdef
  have hU : Continuous U := h.cont.comp continuous_real_toNNReal
  have hσU : Continuous (fun s => σ * U s) := continuous_const.mul hU
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  have hr1 : (0 : ℝ) < r := by exact_mod_cast hr
  have hlife : (r : ℝ≥0∞) < Q.life := by rw [h.life]; exact ENNReal.coe_lt_top
  obtain ⟨R, V, γ, hR, hV, hV0, hγ, hVE, -⟩ :=
    N4_6Zip.exists_global_prefix h.gen h.cont h.zero hlife
  have hVU : EqOn V U (Icc 0 (r : ℝ)) := fun s hs => hVE ⟨hs.1, hs.2.trans hR.le⟩
  set G : ℂ → ℂ := extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V r) with hGdef
  have hZ := N4_6Zip.zipChart_of_global hr hγ hV hV0 hR hVE
  have hzip : ∀ w ∈ QuantumZipper.Hbar, Q.zipChart r (pt w) = pt (G w) := fun w hw => by
    rw [hZ.2 (N1_1.pt_mem_cl hw)]
    exact N4_6Zip.uzChart_coe_of_mem hw
  have hGH : ∀ w ∈ IGBlueprint.H, G w = QuantumZipper.fwdMapInv V r w := fun w hw => by
    have h1 := hzip w (QuantumZipper.H_subset_Hbar hw)
    rw [hZ.2 (N1_1.pt_mem_cl (QuantumZipper.H_subset_Hbar hw)),
      N6_3Inv.uzChart_pt hV hV0 hr0 hw] at h1
    exact (OnePoint.coe_injective h1).symm
  have hGmem : ∀ w ∈ IGBlueprint.H, G w ∈ IGBlueprint.H \ QuantumZipper.fwdHull V r := by
    intro w hw
    rw [hGH w hw]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hV hV0 hr0 hw
  have hemb : Topology.IsEmbedding ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding
  have hGc : ContinuousOn G QuantumZipper.Hbar := by
    refine hemb.continuousOn_iff.2 ?_
    have h1 : ContinuousOn (fun w : ℂ => Q.zipChart r (pt w)) QuantumZipper.Hbar :=
      hZ.1.comp hemb.continuous.continuousOn fun w hw => N1_1.pt_mem_cl hw
    exact h1.congr fun w hw => (hzip w hw).symm
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ QuantumZipper.Hbar := fun x => by
    change 0 ≤ (x : ℂ).im
    simp
  have hne : ∀ y ∈ QuantumZipper.Hbar, (𝓝[IGBlueprint.H] y).NeBot := fun y hy => by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have hcl : closure IGBlueprint.H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
    rw [hcl]
    exact hy
  have hL2 : ∀ (y : ℝ) (v : ℝ → ℂ), QuantumZipper.IsForwardSol V (y : ℂ) r v → G (v r) = y := by
    intro y v hv
    obtain ⟨⟨ρ, hρ, hsub⟩, htend, -⟩ := QuantumZipper.RS.fwdFlow_near_alive_real hV hr0 hv
    have hvr : v r ∈ QuantumZipper.Hbar := by
      change 0 ≤ (v r).im
      rw [QuantumZipper.F1.im_eq_zero_of_isForwardSol_ofReal hv ⟨hr0, le_rfl⟩]
    have hball : ∀ᶠ z in 𝓝[IGBlueprint.H] (y : ℂ),
        z ∈ IGBlueprint.H \ QuantumZipper.fwdHull V r := by
      filter_upwards [inter_mem_nhdsWithin IGBlueprint.H (ball_mem_nhds (y : ℂ) hρ)] with z hz
      exact hsub ⟨hz.2, hz.1⟩
    have h1 : Tendsto (QuantumZipper.fwdMap V r) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝[QuantumZipper.Hbar] (v r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨htend, hball.mono fun z hz => ?_⟩
      exact QuantumZipper.H_subset_Hbar (QuantumZipper.FwdHolo.mapsTo_fwdMap hV hr0 hz)
    have h2 : Tendsto (fun z => G (QuantumZipper.fwdMap V r z)) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝 (G (v r))) := (hGc (v r) hvr).tendsto.comp h1
    have h3 : Tendsto (fun z => G (QuantumZipper.fwdMap V r z)) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝 (y : ℂ)) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id).congr' ?_
      refine hball.mono fun z hz => ?_
      show z = G (QuantumZipper.fwdMap V r z)
      rw [hGH _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hV hr0 hz),
        QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hr0 hz]
    have := hne (y : ℂ) (hreal y)
    exact tendsto_nhds_unique h2 h3
  -- the forward map is a bounded perturbation of the identity
  obtain ⟨Mv, hMv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (r : ℝ))).exists_bound_of_continuousOn
    hV.continuousOn
  have hMv' : ∀ t ∈ Icc (0 : ℝ) r, |V t| ≤ Mv := fun t ht => hMv t ht
  have hMv0 : 0 ≤ Mv := (abs_nonneg _).trans (hMv' 0 ⟨le_rfl, hr0⟩)
  set C : ℝ := 24 * Mv + 8 * Real.sqrt r with hC
  have hC0 : 0 ≤ C := by
    have := Real.sqrt_nonneg (r : ℝ)
    positivity
  have hsub : ∀ s ∈ Ioc (0 : ℝ) r, ∀ w ∈ IGBlueprint.H \ QuantumZipper.fwdHull V r,
      ‖QuantumZipper.fwdMap V s w - w‖ ≤ C := by
    intro s hs w hw
    have hws : w ∈ IGBlueprint.H \ QuantumZipper.fwdHull V s := by
      obtain ⟨hz0, T', hT', u, hu⟩ := (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hr0).1 hw
      exact (QuantumZipper.FwdHolo.mem_compl_fwdHull_iff hs.1.le).2
        ⟨hz0, T', hs.2.trans_lt hT', u, hu⟩
    refine (QuantumZipper.CoreArc.norm_fwdMap_sub_le_uniform hV hV0 hs.1
      (fun t ht => hMv' t ⟨ht.1, ht.2.trans hs.2⟩) hws).trans ?_
    have := Real.sqrt_le_sqrt hs.2
    linarith
  have hGfar : ∀ u : ℝ, ‖G u - u‖ ≤ C := by
    intro u
    have h1 : ∀ w ∈ IGBlueprint.H, ‖G w - w‖ ≤ C := fun w hw => by
      have h2 := hsub r ⟨hr1, le_rfl⟩ (G w) (hGmem w hw)
      rw [hGH w hw, QuantumZipper.RS.fwdMap_fwdMapInv hV hV0 hr0 hw, norm_sub_rev, ← hGH w hw] at h2
      exact h2
    have := hne (u : ℂ) (hreal u)
    have ht : Tendsto (fun w => ‖G w - w‖) (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝 ‖G u - u‖) :=
      (((hGc u (hreal u)).mono QuantumZipper.H_subset_Hbar).sub continuousWithinAt_id).norm
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall h1)
  -- a far point of the side of the incoming curve
  set N : ℝ := 2 * C + 2 * r + 5 with hN
  set M : ℝ := max (MartChar.RealFlow.rightImg (fun s => σ * U s) 0 r + 1) (σ * U r + N) with hM
  have hMlt : MartChar.RealFlow.rightImg (fun s => σ * U s) 0 r < M :=
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  obtain ⟨x₀, hx₀, hal, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq hσU hr0 hMlt
  have hcf : N ≤ MartChar.RealFlow.cflow (fun s => σ * U s) x₀ r := by
    have h1 : σ * U r + N ≤ M := le_max_right _ _
    unfold MartChar.RealFlow.gImg at hg
    linarith
  set u : ℝ := σ * MartChar.RealFlow.cflow (fun s => σ * U s) x₀ r with hu
  set y : ℝ := σ * x₀ with hy
  have hGu : G u = y := by
    have hsol := isForwardSol_eqOn (V := V) hVU.symm (sol_of_alive_side hU hσ hal)
    exact hL2 _ _ hsol
  have huabs : N ≤ |u| := by
    rw [hu, abs_mul, hσa, one_mul]
    exact hcf.trans (le_abs_self _)
  have hyabs : C + 2 * r + 5 ≤ |y| := by
    have h1 := hGfar u
    rw [hGu] at h1
    have h2 := norm_sub_norm_le (u : ℂ) (y : ℂ)
    rw [norm_sub_rev, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h2
    linarith
  have hyray : y ∈ p.side.ray := by
    rw [h.side]
    change 0 < σ * y
    rw [hy, ← mul_assoc, hσ2, one_mul]
    exact hx₀
  have hp := h.chord
  -- the chart is real there
  have hchart : (value (p.chart (pt (y : ℂ)))).im = 0 := by
    have h1 : p.chart (realPt y) ∈ p.base := ⟨realPt y, ⟨y, hyray, rfl⟩, rfl⟩
    obtain ⟨y', -, hy'⟩ := hp.2.2.2.2.2.1 h1
    have h2 : p.chart (pt (y : ℂ)) = pt (y' : ℂ) := hy'.symm
    rw [h2]
    change ((y' : ℂ)).im = 0
    simp
  set x : ℝ := u / ℓ with hx
  have hℓx : (ℓ : ℂ) * (x : ℂ) = (u : ℂ) := by
    rw [hx]
    push_cast
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hℓ.ne')
  refine ⟨x, ?_, ?_⟩
  · change (value (p.chart (Q.zipChart r (pt ((ℓ : ℂ) * x))))).im = 0
    rw [hℓx, hzip _ (hreal u), hGu]
    exact hchart
  have hmulH : ∀ z ∈ IGBlueprint.H, (ℓ : ℂ) * z ∈ IGBlueprint.H := fun z hz => by
    change 0 < ((ℓ : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hℓ hz
  have hw : Tendsto (fun z => G (ℓ * z)) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[IGBlueprint.H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
      (hGmem _ (hmulH z hz)).1⟩
    have h1 : Tendsto (fun z : ℂ => (ℓ : ℂ) * z) (𝓝[IGBlueprint.H] (x : ℂ))
        (𝓝[QuantumZipper.Hbar] (u : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
        QuantumZipper.H_subset_Hbar (hmulH z hz)⟩
      rw [← hℓx]
      exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    rw [← hGu]
    exact (hGc u (hreal u)).tendsto.comp h1
  have harg : Tendsto p.arg (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) :=
    hp.2.2.2.2.2.2.2.2.2.2 y hyray
  have h1 : ∀ᶠ z in 𝓝[IGBlueprint.H] (x : ℂ), dist (p.arg (G (ℓ * z))) 0 < 1 :=
    Metric.tendsto_nhds.1 (harg.comp hw) 1 one_pos
  have h2 : ∀ᶠ z in 𝓝[IGBlueprint.H] (x : ℂ), C + 2 * r + 3 ≤ ‖G (ℓ * z)‖ := by
    have h3 : Tendsto (fun z => ‖G (ℓ * z)‖) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 ‖(y : ℂ)‖) :=
      (hw.mono_right nhdsWithin_le_nhds).norm
    refine h3.eventually (Ici_mem_nhds ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  filter_upwards [h1, h2, eventually_mem_nhdsWithin] with z hz1 hz2 hzH
  have hℓz := hmulH z hzH
  have hw1 := hGmem _ hℓz
  set w : ℂ := G (ℓ * z) with hwdef
  have hun : Q.unzip r ((ℓ : ℂ) * z) = w := by
    rw [hwdef, hGH _ hℓz]
    change QuantumZipper.fwdMapInv U r _ = _
    rw [InteractingSLE.fwdMapInv_eq_of_eqOn hr0 hR hVE]
  have hL : QuantumZipper.logDerivFwd U r = QuantumZipper.logDerivFwd V r :=
    (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hr0 hVU).symm
  have hlog : ‖QuantumZipper.logDerivFwd V r w‖ ≤ 1 / 4 := by
    have hd : 2 * (r : ℝ) + 3 ≤ ‖w‖ - C := by linarith
    have hd0 : 0 < ‖w‖ - C := by linarith
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) r,
        ‖2 / QuantumZipper.fwdMap V s w ^ 2‖ ≤ 2 / (‖w‖ - C) ^ 2 := by
      intro s hs
      rw [uIoc_of_le hr0] at hs
      have h4 := hsub s hs w hw1
      have h5 := norm_sub_norm_le w (QuantumZipper.fwdMap V s w)
      rw [norm_sub_rev] at h5
      have h6 : ‖w‖ - C ≤ ‖QuantumZipper.fwdMap V s w‖ := by linarith
      rw [norm_div, norm_pow, RCLike.norm_ofNat]
      gcongr
    have h7 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    unfold QuantumZipper.logDerivFwd
    rw [norm_neg]
    refine h7.trans ?_
    rw [sub_zero, abs_of_nonneg hr0, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h8 : (2 * (r : ℝ) + 3) ^ 2 ≤ (‖w‖ - C) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hd 2
    nlinarith
  rw [dist_zero_right, Real.norm_eq_abs] at hz1
  change |cutArg p Q r ℓ z| < π / 2
  unfold cutArg
  rw [← hUdef, hun, hL]
  have h9 := (Complex.abs_im_le_norm _).trans hlog
  refine (abs_sub _ _).trans_lt ?_
  linarith [Real.pi_gt_three]

end IGBlueprint.Lib.N27_4
