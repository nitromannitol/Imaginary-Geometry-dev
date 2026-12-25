import MoT.S07CP

/-!
# 11.M1, part E: bounded drift

`exists_bm`: a Brownian motion plus the integral of `c / min(Z, -δ)`, up to the time `s`, is a Brownian motion under an equivalent law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Girsanov
open scoped NNReal ENNReal

namespace MoT.S11M1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The cut drift. -/
def cutDrift (c δ : ℝ) (s : ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Iic s).indicator (fun _ => (1 : ℝ)) t * (c * (min (Z t ω) (-δ))⁻¹)

theorem exists_bm [IsProbabilityMeasure P] {B Z : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hF : Lev.IsIncrFilt 𝓕 B P)
    (hZ : ∀ t, Measurable[𝓕 t] (Z t)) (hZc : ∀ ω, Continuous (Z · ω)) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (s : ℝ≥0) :
    ∃ (Q : Measure Ω) (X : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure Q ∧ P ≪ Q ∧ IsFilteredBrownianReal 𝓕 X Q ∧ (∀ ω, Continuous (X · ω)) ∧
      (∀ ω, X 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t ≤ s, X t ω = B t ω + ∫ x in (0 : ℝ)..t, c * (min (Z x.toNNReal ω) (-δ))⁻¹ := by
  obtain ⟨B₁, b1, b2, b3, b4⟩ := S07C.good_bm hB hF
  have hneg : ∀ t ω, min (Z t ω) (-δ) < 0 := fun t ω => (min_le_right _ _).trans_lt (neg_neg_of_pos hδ)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => c * (min (Z t ω) (-δ))⁻¹
  have hRc : ∀ ω, Continuous (R · ω) := fun ω =>
    continuous_const.mul (((hZc ω).min continuous_const).inv₀ fun t => (hneg t ω).ne)
  have hRm : ∀ t, Measurable[𝓕 t] (R t) := fun t => (((hZ t).min measurable_const).inv).const_mul c
  have hRp : IsStronglyProgressive 𝓕 R := StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => (hRm t).stronglyMeasurable) hRc
  have hIp : IsStronglyProgressive 𝓕 fun (t : ℝ≥0) (_ : Ω) => (Iic s).indicator (fun _ => (1 : ℝ)) t := fun t => by
    have h1 : Measurable fun x : ℝ≥0 => (Iic s).indicator (fun _ => (1 : ℝ)) x := measurable_const.indicator measurableSet_Iic
    exact ((h1.comp measurable_subtype_coe).comp (@measurable_fst _ Ω _ (𝓕 t))).stronglyMeasurable
  have hθ : IsStronglyProgressive 𝓕 (cutDrift c δ s Z) := hIp.mul hRp
  have hθb : ∀ t ω, |cutDrift c δ s Z t ω| ≤ |c| * δ⁻¹ := fun t ω => by
    have h1 : |(Iic s).indicator (fun _ => (1 : ℝ)) t| ≤ 1 := by
      by_cases h : t ∈ Iic s
      · rw [indicator_of_mem h, abs_one]
      · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one
    have h2 : |(min (Z t ω) (-δ))⁻¹| ≤ δ⁻¹ := by
      rw [abs_inv, abs_of_neg (hneg t ω)]
      exact inv_anti₀ hδ (by linarith [min_le_right (Z t ω) (-δ)])
    rw [cutDrift, abs_mul, abs_mul]
    calc _ ≤ 1 * (|c| * δ⁻¹) := mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hθr : IsRiemannRegular P (cutDrift c δ s Z) := ae_of_all _ fun ω => ae_of_all _ fun u => by
    set v := u.toNNReal
    by_cases hv : v ≤ s
    · refine ((hRc ω).continuousWithinAt).congr (fun t ht => ?_) ?_
      · rw [cutDrift, indicator_of_mem (mem_Iic.2 ((mem_Iic.1 ht).trans hv)), one_mul]
      · rw [cutDrift, indicator_of_mem (mem_Iic.2 hv), one_mul]
    · have h1 : (fun t => cutDrift c δ s Z t ω) =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 hv)] with t ht
        rw [cutDrift, indicator_of_notMem (fun h => absurd (mem_Iic.1 h) (not_le.2 ht)), zero_mul]
      exact (continuousAt_const.congr h1.symm).continuousWithinAt
  have hθT : ∀ t ω, s + 1 ≤ t → cutDrift c δ s Z t ω = 0 := fun t ω ht => by
    have : ¬ t ≤ s := not_le.2 (lt_of_lt_of_le (lt_add_of_pos_right s one_pos) ht)
    rw [cutDrift, indicator_of_notMem (fun h => this (mem_Iic.1 h)), zero_mul]
  have := isFilteredPreBrownian_of_isFilteredBrownianReal b3
  have hQ := isEquivProbMeasure_girsanovMeasure (B := B₁) (P := P) hθ.stronglyAdapted hθb hθr (s + 1)
  refine ⟨girsanovMeasure P 𝓕 B₁ (cutDrift c δ s Z) (s + 1), girsanovProcess B₁ (cutDrift c δ s Z), hQ.isProb, hQ.ac',
    isFilteredBrownianReal_girsanov b3 hθ hθb hθr hθT, fun ω => (b1 ω).add (continuous_drift hθ hθb ω), fun ω => ?_, ?_⟩
  · simp [girsanovProcess, drift, b2]
  · filter_upwards [b4] with ω h t ht
    rw [girsanovProcess, h, drift]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le t.coe_nonneg] at hx
    have hxs : x.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe.2 hx.2).trans ht
    simp only [cutDrift, indicator_of_mem (mem_Iic.2 hxs), one_mul]

end MoT.S11M1
