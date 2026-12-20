import MathFin.Probability.Martingales.LevyExpMartingale

/-! A bounded martingale with a Lipschitz bracket admits the exponential
martingales needed for a change of time. Rescaling reduces the clock speed
to one without changing the filtration or the parameter in the conclusion. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M I : ℝ≥0 → Ω → ℝ} {K : ℝ}

theorem exp_of_lipschitz_bracket (hM : Martingale M 𝓕 P)
    (hQ : Martingale (fun t ω => M t ω ^ 2 - I t ω) 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) (hc : ∀ ω, Continuous (M · ω))
    (hi : ∀ ω, I 0 ω = 0)
    (hs : ∀ p q : ℝ≥0, p ≤ q → ∀ ω, 0 ≤ I q ω - I p ω ∧
      I q ω - I p ω ≤ K * ((q : ℝ) - p)) (ν : ℝ) :
    Martingale (fun t ω => Real.exp (ν * M t ω - ν ^ 2 * I t ω / 2)) 𝓕 P := by
  set L : ℝ := max K 0 + 1 with hL
  have hL0 : 0 < L := by positivity
  have hKL : K ≤ L := by rw [hL]; linarith [le_max_left K 0]
  set c : ℝ := Real.sqrt L with hcdef
  have hc0 : 0 < c := Real.sqrt_pos.2 hL0
  have hcL : c ^ 2 = L := Real.sq_sqrt hL0.le
  set M' : ℝ≥0 → Ω → ℝ := fun t ω => c⁻¹ * M t ω
  set A' : ℝ≥0 → Ω → ℝ := fun t ω => L⁻¹ * I t ω
  have hA' : MathFin.LevyQuadraticSums.IsSlowClock A' := by
    refine ⟨fun ω => by simp [A', hi], fun p q hpq ω => ?_, fun p q hpq ω => ?_⟩
    · simp only [A', ← mul_sub]
      exact mul_nonneg (inv_nonneg.2 hL0.le) (hs p q hpq ω).1
    · simp only [A', ← mul_sub]
      rw [inv_mul_le_iff₀ hL0]
      exact (hs p q hpq ω).2.trans
        (mul_le_mul_of_nonneg_right hKL (sub_nonneg.2 (NNReal.coe_le_coe.2 hpq)))
  have hM' : Martingale M' 𝓕 P := by
    have := hM.smul c⁻¹
    convert this using 1
    funext t ω
    simp [M']
  have hQ' : Martingale (fun t ω => M' t ω ^ 2 - A' t ω) 𝓕 P := by
    have := hQ.smul L⁻¹
    convert this using 1
    funext t ω
    simp only [M', A', Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hcL]
    ring
  have hK' : ∀ t ω, |M' t ω| ≤ c⁻¹ * K := fun t ω => by
    simp only [M', abs_mul, abs_inv, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_left (hK t ω) (inv_nonneg.2 hc0.le)
  have hc' : ∀ ω, Continuous fun t => M' t ω := fun ω => continuous_const.mul (hc ω)
  have he := MathFin.LevyExpMartingale.martingale_exp hA' hM' hQ' hK' hc' (ν * c)
  convert he using 1
  funext t ω
  simp only [M', A', mul_pow, hcL, mul_assoc, mul_inv_cancel_left₀ hc0.ne',
    mul_inv_cancel_left₀ hL0.ne']

end IGBlueprint.Lib.N4_1
