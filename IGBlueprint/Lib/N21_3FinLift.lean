import IGBlueprint.Lib.N21_3FinSide

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: from the separator direction to the separator angle -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

/-- A continuous angle with absolutely continuous sine and cosine is the primitive of its
almost everywhere derivative. -/
theorem lift_of_ac {V κ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hV : ContinuousOn V (Icc a b))
    (hc : AbsolutelyContinuousOnInterval (fun v => Real.cos (V v)) a b)
    (hs : AbsolutelyContinuousOnInterval (fun v => Real.sin (V v)) a b)
    (hκ : IntervalIntegrable κ volume a b)
    (hd : ∀ᵐ v, v ∈ Icc a b → HasDerivAt V (κ v) v) : V b - V a = ∫ v in a..b, κ v := by
  let K : ℝ → ℝ := fun t => ∫ v in a..t, κ v
  have hK : AbsolutelyContinuousOnInterval K a b :=
    hκ.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hK' := hκ.ae_hasDerivAt_integral
  let G : ℝ → ℝ := fun t => V t - V a - K t
  have hdG : ∀ᵐ v, v ∈ uIcc a b → HasDerivAt G 0 v := by
    filter_upwards [hd, hK'] with v h1 h2 hv
    have h3 := ((h1 (by rwa [uIcc_of_le hab] at hv)).sub_const (V a)).sub (h2 hv a (by simp))
    rwa [sub_self] at h3
  have hcK : AbsolutelyContinuousOnInterval (fun v => Real.cos (V a + K v)) a b :=
    LipschitzWith.comp_absolutelyContinuousOnInterval (f := fun x => Real.cos (V a + x)) (K := 1)
      (LipschitzWith.of_dist_le_mul fun x y => by
        have h := Real.lipschitzWith_cos.dist_le_mul (V a + x) (V a + y)
        rwa [dist_add_left] at h) hK
  have hsK : AbsolutelyContinuousOnInterval (fun v => Real.sin (V a + K v)) a b :=
    LipschitzWith.comp_absolutelyContinuousOnInterval (f := fun x => Real.sin (V a + x)) (K := 1)
      (LipschitzWith.of_dist_le_mul fun x y => by
        have h := Real.lipschitzWith_sin.dist_le_mul (V a + x) (V a + y)
        rwa [dist_add_left] at h) hK
  have hAC : AbsolutelyContinuousOnInterval (fun v => Real.cos (G v)) a b := by
    have h := (hc.fun_mul hcK).add (hs.fun_mul hsK)
    refine h.congr fun v _ => ?_
    show Real.cos (V v) * Real.cos (V a + K v) + Real.sin (V v) * Real.sin (V a + K v) =
      Real.cos (V v - V a - K v)
    rw [← Real.cos_sub]; congr 1; ring
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hdG] with v h hv
    simpa using (h hv).cos)
  have hGa : G a = 0 := by simp [G, K]
  have h1 : ∀ v ∈ Icc a b, Real.cos (G v) = 1 := fun v hv => by
    have e1 : Real.cos (G v) = C := hC v (by rwa [uIcc_of_le hab])
    have e2 : Real.cos (G a) = C := hC a (by simp)
    rw [e1, ← e2, hGa, Real.cos_zero]
  have hGc : ContinuousOn G (Icc a b) := by
    have h := hK.continuousOn
    rw [uIcc_of_le hab] at h
    exact (hV.sub continuousOn_const).sub h
  have hGb : G b = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (h1 b ⟨hab, le_rfl⟩)
    have hpi := Real.pi_pos
    have hn0 : n ≠ 0 := by rintro rfl; exact hne (by rw [← hn]; simp)
    rcases lt_or_gt_of_ne hn0 with h | h
    · have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      have hm : -π ∈ Icc (G b) (G a) := ⟨by rw [← hn]; nlinarith, by rw [hGa]; linarith⟩
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc' hab hGc hm
      have h3 := h1 v hv
      rw [hv', Real.cos_neg, Real.cos_pi] at h3; norm_num at h3
    · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hm : π ∈ Icc (G a) (G b) := ⟨by rw [hGa]; linarith, by rw [← hn]; nlinarith⟩
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hab hGc hm
      have h3 := h1 v hv
      rw [hv', Real.cos_pi] at h3; norm_num at h3
  have : V b - V a - K b = 0 := hGb
  linarith

section Glue

variable {U X : ℝ → ℝ} (hX : Continuous X) (hXm : ∀ t, X t ∈ Icc 0 (2 * π))
  (h0 : ∀ᵐ v, 0 < Real.sin (X v / 2))
  (hi : ∀ a b, IntervalIntegrable (fun v => (Real.sin (X v / 2))⁻¹) volume a b)

include hXm in
theorem mem_Ioo_of_sin_pos {v : ℝ} (h : 0 < Real.sin (X v / 2)) : X v ∈ Ioo 0 (2 * π) := by
  have hm := hXm v
  constructor
  · rcases hm.1.eq_or_lt with h1 | h1
    · rw [← h1] at h; simp at h
    · exact h1
  · rcases hm.2.eq_or_lt with h1 | h1
    · rw [h1, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_pi] at h; exact absurd h (lt_irrefl _)
    · exact h1

include hX h0 hi in
/-- The cotangent of the half gap is locally integrable. -/
theorem intervalIntegrable_cot_half (a b : ℝ) :
    IntervalIntegrable (fun v => Real.cot (X v / 2)) volume a b := by
  refine (hi a b).mono_fun
    (GapContraction.measurable_cot'.comp (hX.measurable.div_const 2)).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [h0] with v hv
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.cot_eq_cos_div_sin, abs_div, abs_inv,
    div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

include hX hXm h0 hi in
/-- **Local passive equations give the passive equation from every cut.** -/
theorem passiveFrom_of_local
    (hloc : ∀ τ, ∃ δ > 0, ∀ a b, a ≤ b → a ∈ Ioo (τ - δ) (τ + δ) → b ∈ Ioo (τ - δ) (τ + δ) →
      (U b + X b) - (U a + X a) = ∫ v in a..b, Real.cot (X v / 2)) (c : ℝ) :
    PassiveFrom U X c := by
  have hcot := intervalIntegrable_cot_half hX h0 hi
  -- the global equation
  have hglob : ∀ a b, (U b + X b) - (U a + X a) = ∫ v in a..b, Real.cot (X v / 2) := by
    let W : ℝ → ℝ := fun t => U t + X t - ∫ v in (0 : ℝ)..t, Real.cot (X v / 2)
    have hW : ∀ τ, HasDerivAt W 0 τ := fun τ => by
      obtain ⟨δ, hδ, h⟩ := hloc τ
      have hτ : τ ∈ Ioo (τ - δ) (τ + δ) := ⟨by linarith, by linarith⟩
      refine (hasDerivAt_const τ (W τ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hcot 0 τ) (hcot τ t)
      rcases le_total τ t with h1 | h1
      · have h2 := h τ t h1 hτ ht
        simp only [W]; linarith
      · have h2 := h t τ h1 ht hτ
        rw [intervalIntegral.integral_symm] at h2
        simp only [W]; linarith
    intro a b
    have h1 : W a = W b := is_const_of_deriv_eq_zero (fun t => (hW t).differentiableAt)
      (fun t => (hW t).deriv) a b
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hcot 0 a) (hcot a b)
    simp only [W] at h1; linarith
  -- translation of integrals
  have hae : ∀ᵐ u : ℝ, 0 < Real.sin (X (c + u) / 2) :=
    (quasiMeasurePreserving_add_left volume c).ae h0
  have hshift : ∀ (f : ℝ → ℝ) (t : ℝ≥0),
      EqOn (fun u : ℝ => f (X (c + (u.toNNReal : ℝ)))) (fun u => f (X (c + u))) (uIoc 0 (t : ℝ)) :=
    fun f t u hu => by
      rw [uIoc_of_le t.coe_nonneg] at hu
      show f (X (c + (u.toNNReal : ℝ))) = f (X (c + u))
      rw [Real.coe_toNNReal _ hu.1.le]
  have hii : ∀ t : ℝ≥0, IntervalIntegrable (fun u => (Real.sin (X (c + u) / 2))⁻¹) volume 0 t :=
    fun t => by
      have h := (hi c (c + t)).comp_add_left c
      simpa using h
  refine ⟨hX.comp (continuous_const.add NNReal.continuous_coe), hXm _, fun t =>
    ⟨hXm _, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with u hu hut
    show X (c + (u.toNNReal : ℝ)) ∈ _
    rw [Real.coe_toNNReal _ hut.1]
    exact mem_Ioo_of_sin_pos hXm hu
  · refine IntervalIntegrable.congr (fun u hu => (hshift (fun x => x⁻¹) t hu).symm) ?_
    refine (hii t).mono_fun (by
      exact ((hX.comp (continuous_const.add continuous_id)).measurable.inv).aestronglyMeasurable) ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hae] with u hu
    have h1 := mem_Ioo_of_sin_pos hXm (v := c + u) hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1.1), abs_of_pos (inv_pos.2 hu)]
    refine inv_anti₀ hu ?_
    have := Real.sin_le (by linarith [h1.1] : 0 ≤ X (c + u) / 2)
    linarith [h1.1]
  · refine IntervalIntegrable.congr (fun u hu => (hshift (fun x => (2 * π - x)⁻¹) t hu).symm) ?_
    refine (hii t).mono_fun (by
      exact ((measurable_const.sub
        (hX.comp (continuous_const.add continuous_id)).measurable).inv).aestronglyMeasurable) ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hae] with u hu
    have h1 := mem_Ioo_of_sin_pos hXm (v := c + u) hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [h1.2])),
      abs_of_pos (inv_pos.2 hu)]
    refine inv_anti₀ hu ?_
    have := Real.sin_le (by linarith [h1.2] : 0 ≤ (2 * π - X (c + u)) / 2)
    rw [show (2 * π - X (c + u)) / 2 = π - X (c + u) / 2 by ring, Real.sin_pi_sub] at this
    linarith [h1.2]
  · have h1 := hglob c (c + t)
    have h2 : cotInt (fun s : ℝ≥0 => X (c + s)) t = ∫ v in c..(c + t), Real.cot (X v / 2) := by
      unfold cotInt
      rw [intervalIntegral.integral_congr_ae
        (g := fun u => Real.cot (X (c + u) / 2)) (Eventually.of_forall fun u hu =>
          hshift (fun x => Real.cot (x / 2)) t hu),
        intervalIntegral.integral_comp_add_left (fun u => Real.cot (X u / 2)) c, add_zero]
    simp only [h2, Real.sqrt_one, NNReal.coe_zero, add_zero]
    linarith

end Glue

end IGBlueprint.Lib.N21_3Fin
