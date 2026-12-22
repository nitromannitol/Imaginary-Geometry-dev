import IGBlueprint.Lib.N22_1PasSide

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 22.1: gluing the separator equation along one ray, up to the stop -/

namespace IGBlueprint.Lib.N22_1Pas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

/-- Cutting the integrand outside an interval does not change the integrals inside it. -/
theorem int_indicator {κ : ℝ → ℝ} {S S' a b : ℝ} (ha : S ≤ a) (hab : a ≤ b) (hb : b ≤ S') :
    ∫ v in a..b, (Ioc S S').indicator κ v = ∫ v in a..b, κ v := by
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
  rw [uIoc_of_le hab] at hv
  exact indicator_of_mem (show v ∈ Ioc S S' from ⟨ha.trans_lt hv.1, hv.2.trans hb⟩) κ

theorem ii_indicator {κ : ℝ → ℝ} {S S' : ℝ} (hκ : IntegrableOn κ (Ioc S S')) (a b : ℝ) :
    IntervalIntegrable ((Ioc S S').indicator κ) volume a b :=
  ((integrable_indicator_iff measurableSet_Ioc).2 hκ).intervalIntegrable

/-- A local primitive relation inside an interval holds on the closed interval. -/
theorem eq_of_local {V κ : ℝ → ℝ} {S S' : ℝ} (hV : Continuous V) (hκ : IntegrableOn κ (Ioc S S'))
    (hloc : ∀ τ ∈ Ioo S S', ∃ δ > 0, ∀ a b, a ≤ b → a ∈ Ioo (τ - δ) (τ + δ) →
      b ∈ Ioo (τ - δ) (τ + δ) → a ∈ Ioo S S' → b ∈ Ioo S S' → V b - V a = ∫ v in a..b, κ v) :
    ∀ t ∈ Icc S S', V t - V S = ∫ v in S..t, κ v := by
  intro t ht
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1]; simp
  have hSS : S < S' := h1.trans_le ht.2
  set κ' := (Ioc S S').indicator κ with hκ'
  have hI := ii_indicator hκ
  let W : ℝ → ℝ := fun t => V t - ∫ v in S..t, κ' v
  have hWc : Continuous W := hV.sub (intervalIntegral.continuous_primitive hI S)
  have hW : ∀ τ ∈ Ioo S S', HasDerivAt W 0 τ := fun τ hτ => by
    obtain ⟨δ, hδ, h⟩ := hloc τ hτ
    have hτ1 : τ ∈ Ioo (τ - δ) (τ + δ) := ⟨by linarith, by linarith⟩
    refine (hasDerivAt_const τ (W τ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ1.1 hτ1.2, Ioo_mem_nhds hτ.1 hτ.2] with t ht1 ht2
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hI S τ) (hI τ t)
    rcases le_total τ t with h1 | h1
    · have h2 := h τ t h1 hτ1 ht1 hτ ht2
      rw [← int_indicator hτ.1.le h1 ht2.2.le] at h2
      simp only [W]; linarith
    · have h2 := h t τ h1 ht1 hτ1 ht2 hτ
      rw [← int_indicator ht2.1.le h1 hτ.2.le, intervalIntegral.integral_symm] at h2
      simp only [W]; linarith
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hSS
  have hc : ∀ u ∈ Ioo S S', W u = W m := fun u hu =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hW x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hW x hx).deriv) hu hm
  have hcl : Icc S S' ⊆ {u | W u = W m} := by
    rw [← closure_Ioo hSS.ne]
    exact closure_minimal hc (isClosed_eq hWc continuous_const)
  have h2 : W t = W m := hcl ht
  have h3 : W S = W m := hcl ⟨le_rfl, hSS.le⟩
  rw [← int_indicator le_rfl ht.1 ht.2]
  have h4 : W t = W S := h2.trans h3.symm
  simp only [W, intervalIntegral.integral_same] at h4
  linarith

/-- A primitive relation at rational distances extends to all times. -/
theorem ext_rat {G ℓ : ℝ → ℝ} (hG : Continuous G) (hℓ : ∀ a b, IntervalIntegrable ℓ volume a b)
    {S1 S2 : ℝ} (h : ∀ r : ℚ≥0, S1 + ((r : ℝ≥0) : ℝ) < S2 →
      G (S1 + ((r : ℝ≥0) : ℝ)) - G S1 = ∫ v in S1..(S1 + ((r : ℝ≥0) : ℝ)), ℓ v) :
    ∀ t, S1 ≤ t → t < S2 → G t - G S1 = ∫ v in S1..t, ℓ v := by
  intro t h1 h2
  have hcl : IsClosed {t : ℝ | G t - G S1 = ∫ v in S1..t, ℓ v} :=
    isClosed_eq (hG.sub continuous_const) (intervalIntegral.continuous_primitive hℓ S1)
  refine hcl.closure_subset_iff.2 le_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
    (show t - S1 < min (t + ε) S2 - S1 by linarith [lt_min (show t < t + ε by linarith) h2])
  have hr0 : 0 ≤ r := by
    have : (0 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  obtain ⟨r', hr'⟩ : ∃ r' : ℚ≥0, (r' : ℚ) = r := ⟨⟨r, hr0⟩, rfl⟩
  have e1 : ((r' : ℝ≥0) : ℝ) = r := by
    have h3 : ((r' : ℝ≥0) : ℝ) = ((r' : ℚ) : ℝ) := by norm_cast
    rw [h3, hr']
  have h5 := min_le_left (t + ε) S2
  have h6 := min_le_right (t + ε) S2
  refine ⟨S1 + ((r' : ℝ≥0) : ℝ), h r' (by rw [e1]; linarith), ?_⟩
  rw [e1, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The limiting generators are integrable where the inverse half-gap is. -/
theorem integrableOn_Gs {p : Seed} (hp : p.good) {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0)
    (ch : ContDiff ℝ 3 jh) (γ γ' : Fin 2 → ℝ) {e : PlaneRay} {A : Set ℝ}
    (h0 : ∀ᵐ v ∂(volume.restrict A), 0 < hs v e)
    (hi : IntegrableOn (fun v => (hs v e)⁻¹) A) :
    IntegrableOn (fun v => Gs p j0 jh γ γ' (hs v e) v e) A := by
  obtain ⟨C, hC, hb⟩ := exists_Gs_bound hp c0 ch γ γ'
  refine Integrable.mono' (hi.const_mul C)
    (measurable_Gs_time p c0 ch γ γ' e).aestronglyMeasurable ?_
  filter_upwards [h0] with v hv
  have h1 := (hb _ v e le_rfl hv ((hs_le_one v e).trans one_le_two)).1
  rwa [div_eq_mul_inv] at h1

/-- An absolutely continuous function from its primitive relation at rational distances. -/
theorem ac_of_rat {G ℓ : ℝ → ℝ} (hG : Continuous G) {S S' : ℝ} (hℓ : IntegrableOn ℓ (Ioc S S'))
    {S1 S2 a b : ℝ} (hS1 : S ≤ S1) (hS2 : S2 ≤ S') (ha : S1 ≤ a) (hab : a ≤ b) (hb : b < S2)
    (h : ∀ r : ℚ≥0, S1 + ((r : ℝ≥0) : ℝ) < S2 →
      G (S1 + ((r : ℝ≥0) : ℝ)) - G S1 = ∫ v in S1..(S1 + ((r : ℝ≥0) : ℝ)), ℓ v) :
    AbsolutelyContinuousOnInterval G a b := by
  have hI := ii_indicator hℓ
  have h1 := ext_rat hG hI (S1 := S1) (S2 := S2) fun r hr => by
    rw [int_indicator hS1 (le_add_of_nonneg_right (r : ℝ≥0).coe_nonneg) (hr.le.trans hS2)]
    exact h r hr
  have h3 : AbsolutelyContinuousOnInterval
      (fun t => G S1 + ∫ v in S1..t, (Ioc S S').indicator ℓ v) a b := by
    have h4 := (hI S1 b).absolutelyContinuousOnInterval_intervalIntegral (c := S1) (by simp)
    have h5 : AbsolutelyContinuousOnInterval (fun _ : ℝ => G S1) a b :=
      (LipschitzWith.const (G S1)).lipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
    refine h5.fun_add (h4.mono ?_)
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha
  refine h3.congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  have h6 := h1 t (ha.trans ht.1) (ht.2.trans_lt hb)
  show G S1 + _ = G t
  linarith

/-- The cotangent of the half gap is integrable where the inverse half-gap is. -/
theorem integrableOn_cot {X : ℝ → ℝ} (hX : Continuous X) {A : Set ℝ}
    (h0 : ∀ᵐ v ∂(volume.restrict A), 0 < Real.sin (X v / 2))
    (hi : IntegrableOn (fun v => (Real.sin (X v / 2))⁻¹) A) :
    IntegrableOn (fun v => Real.cot (X v / 2)) A := by
  refine Integrable.mono' hi
    (GapContraction.measurable_cot'.comp (hX.measurable.div_const 2)).aestronglyMeasurable ?_
  filter_upwards [h0] with v hv
  rw [Real.norm_eq_abs, Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hv, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

/-- **Gluing.** Off collisions the separator equation is given; near collisions the sine and the
cosine of the separator angle are absolutely continuous. -/
theorem path_passive {U X : ℝ → ℝ} (hU : Continuous U) (hX : Continuous X)
    (hXm : ∀ t, X t ∈ Icc 0 (2 * π)) {S S' : ℝ}
    (h0 : ∀ᵐ v ∂(volume.restrict (Ioc S S')), 0 < Real.sin (X v / 2))
    (hi : IntegrableOn (fun v => (Real.sin (X v / 2))⁻¹) (Ioc S S'))
    (hoff : ∀ a b : ℝ, S ≤ a → a ≤ b → b ≤ S' → (∀ t ∈ Icc a b, X t ∈ Ioo 0 (2 * π)) →
      (U b + X b) - (U a + X a) = ∫ v in a..b, Real.cot (X v / 2))
    (hac : ∀ τ ∈ Ioo S S', X τ ∉ Ioo 0 (2 * π) → ∃ δ > 0, ∀ a b, a ≤ b →
      a ∈ Ioo (τ - δ) (τ + δ) → b ∈ Ioo (τ - δ) (τ + δ) → a ∈ Ioo S S' → b ∈ Ioo S S' →
      AbsolutelyContinuousOnInterval (fun v => Real.cos (U v + X v)) a b ∧
        AbsolutelyContinuousOnInterval (fun v => Real.sin (U v + X v)) a b) :
    ∀ t ∈ Icc S S', (U t + X t) - (U S + X S) = ∫ v in S..t, Real.cot (X v / 2) := by
  have hcot := integrableOn_cot hX h0 hi
  have hVc : Continuous fun v => U v + X v := hU.add hX
  refine eq_of_local hVc hcot fun τ hτS => ?_
  by_cases hτ : X τ ∈ Ioo 0 (2 * π)
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
      ((isOpen_Ioo.preimage hX).mem_nhds hτ)
    refine ⟨δ, hδ, fun a b hab ha hb haS hbS => hoff a b haS.1.le hab hbS.2.le fun t ht => h t ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  · obtain ⟨δ, hδ, h⟩ := hac τ hτS hτ
    refine ⟨δ, hδ, fun a b hab ha hb haS hbS => ?_⟩
    obtain ⟨h1, h2⟩ := h a b hab ha hb haS hbS
    have hsub : Ioc a b ⊆ Ioc S S' := Ioc_subset_Ioc haS.1.le hbS.2.le
    refine lift_of_ac (V := fun v => U v + X v) hab hVc.continuousOn h1 h2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hcot.mono_set hsub)) ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h0] with v hv hvab
    have hvS : v ∈ Ioo S S' := ⟨haS.1.trans_le hvab.1, hvab.2.trans_lt hbS.2⟩
    have hv' := hv ⟨hvS.1, hvS.2.le⟩
    have hvm := mem_Ioo_of_sin_pos hXm hv'
    have hev : ∀ᶠ u in 𝓝 v, X u ∈ Ioo 0 (2 * π) ∧ u ∈ Ioo S S' := by
      filter_upwards [(isOpen_Ioo.preimage hX).mem_nhds hvm, isOpen_Ioo.mem_nhds hvS] with u h1 h2
        using ⟨h1, h2⟩
    obtain ⟨ε, hε, hb2⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hcc : ContinuousAt (fun v => Real.cot (X v / 2)) v := by
      simp only [Real.cot_eq_cos_div_sin]
      exact ((Real.continuous_cos.comp (hX.div_const 2)).continuousAt).div
        ((Real.continuous_sin.comp (hX.div_const 2)).continuousAt) hv'.ne'
    have hsm : StronglyMeasurableAtFilter (fun v => Real.cot (X v / 2)) (𝓝 v) :=
      (GapContraction.measurable_cot'.comp
        (hX.measurable.div_const 2)).stronglyMeasurable.stronglyMeasurableAtFilter
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (IntervalIntegrable.refl (a := v)) hsm hcc).const_add (U v + X v)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds v hε] with t ht
    have htS := (hb2 t ht).2
    rw [Real.ball_eq_Ioo] at ht
    have hball : ∀ u ∈ Ioo (v - ε) (v + ε), X u ∈ Ioo 0 (2 * π) := fun u hu =>
      (hb2 u (by rwa [Real.ball_eq_Ioo])).1
    rcases le_total v t with h1 | h1
    · have h2 := hoff v t hvS.1.le h1 htS.2.le
        fun u hu => hball u ⟨by linarith [hu.1], hu.2.trans_lt ht.2⟩
      linarith
    · have h2 := hoff t v htS.1.le h1 hvS.2.le
        fun u hu => hball u ⟨ht.1.trans_le hu.1, by linarith [hu.2]⟩
      rw [intervalIntegral.integral_symm] at h2
      linarith

end IGBlueprint.Lib.N22_1Pas
