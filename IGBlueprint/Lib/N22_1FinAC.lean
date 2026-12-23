import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Node 22.1: real and imaginary directions

For a real function with all exponential moments and a bounded weight, the identity
`∫ f exp (s X) = c exp (a s² + b s)` for real `s` and for imaginary `s` are equivalent
(`exp_real`, `exp_imag`), because both sides are entire.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N22_1Fin

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {f : Ω → ℂ}

theorem integrable_exp_abs (hX : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) μ) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * |X ω|)) μ :=
  ProbabilityTheory.integrable_exp_mul_abs (hX a) (by simpa using hX (-a))

theorem differentiable_exp_integral (hXm : AEMeasurable X μ)
    (hX : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) μ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) :
    Differentiable ℂ fun s : ℂ => ∫ ω, f ω * Complex.exp (s * X ω) ∂μ := by
  intro s₀
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun ω => f ω * Complex.exp (s * X ω)) μ := fun s =>
    hf.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable hXm).const_mul s).aestronglyMeasurable)
  have hn : ∀ (s : ℂ) (ω : Ω), ‖Complex.exp (s * X ω)‖ ≤ Real.exp (‖s‖ * |X ω|) := fun s ω => by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hC' : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ |C| := hC.mono fun ω h => h.trans (le_abs_self C)
  have hI := (integrable_exp_abs hX (‖s₀‖ + 2)).const_mul |C|
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
    (F := fun s ω => f ω * Complex.exp (s * X ω))
    (F' := fun s ω => f ω * (Complex.exp (s * X ω) * X ω))
    (x₀ := s₀) (s := Metric.ball s₀ 1) (bound := fun ω => |C| * Real.exp ((‖s₀‖ + 2) * |X ω|))
    (Metric.ball_mem_nhds s₀ one_pos) (Eventually.of_forall hmeas) ?_ ?_ ?_ hI ?_
  · exact h.2.differentiableAt
  · refine hI.mono' (hmeas s₀) (hC'.mono fun ω h => ?_)
    rw [norm_mul]
    refine mul_le_mul h ((hn s₀ ω).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _) (abs_nonneg C)
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · exact hf.mul ((Complex.continuous_exp.comp_aestronglyMeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable hXm).const_mul s₀).aestronglyMeasurable).mul
      (Complex.measurable_ofReal.comp_aemeasurable hXm).aestronglyMeasurable)
  · filter_upwards [hC'] with ω h s hs
    rw [norm_mul]
    refine mul_le_mul h ?_ (norm_nonneg _) (abs_nonneg C)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs' : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have := norm_sub_norm_le s s₀
      rw [Metric.mem_ball, dist_eq_norm] at hs
      linarith
    calc ‖Complex.exp (s * X ω)‖ * |X ω| ≤ Real.exp ((‖s₀‖ + 1) * |X ω|) * Real.exp |X ω| := by
          refine mul_le_mul ((hn s ω).trans (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)))) ?_ (abs_nonneg _) (Real.exp_pos _).le
          linarith [Real.add_one_le_exp |X ω|]
      _ = Real.exp ((‖s₀‖ + 2) * |X ω|) := by rw [← Real.exp_add]; ring_nf
  · refine Eventually.of_forall fun ω s _ => ?_
    have h1 : HasDerivAt (fun s : ℂ => s * (X ω : ℂ)) (X ω : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (X ω : ℂ)
    exact h1.cexp.const_mul (f ω)

/-- Agreement along a sequence of frequencies tending to zero gives agreement everywhere. -/
theorem exp_everywhere (hXm : AEMeasurable X μ)
    (hX : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) μ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) {c a b : ℂ}
    (h : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ∫ ω, f ω * Complex.exp (s * X ω) ∂μ =
      c * Complex.exp (a * s ^ 2 + b * s)) (s : ℂ) :
    ∫ ω, f ω * Complex.exp (s * X ω) ∂μ = c * Complex.exp (a * s ^ 2 + b * s) := by
  have h1 : AnalyticOnNhd ℂ (fun s : ℂ => ∫ ω, f ω * Complex.exp (s * X ω) ∂μ) univ :=
    (differentiable_exp_integral hXm hX hf hC).differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ (fun s : ℂ => c * Complex.exp (a * s ^ 2 + b * s)) univ :=
    (Differentiable.differentiableOn (by fun_prop)).analyticOnNhd isOpen_univ
  exact congrFun (h1.eq_of_frequently_eq h2 h) s

theorem frequently_line (u : ℂ) (hu : u ≠ 0) {q : ℂ → Prop} (h : ∀ t : ℝ, q (t * u)) :
    ∃ᶠ s in 𝓝[≠] (0 : ℂ), q s := by
  have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * u) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this.mul_const u
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 this.ne') hu
  exact h1.frequently (Frequently.of_forall fun n => h _)

theorem exp_of_imag (hXm : AEMeasurable X μ)
    (hX : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) μ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) {c a b : ℂ}
    (h : ∀ t : ℝ, ∫ ω, f ω * Complex.exp (t * Complex.I * X ω) ∂μ =
      c * Complex.exp (a * (t * Complex.I) ^ 2 + b * (t * Complex.I))) (s : ℂ) :
    ∫ ω, f ω * Complex.exp (s * X ω) ∂μ = c * Complex.exp (a * s ^ 2 + b * s) :=
  exp_everywhere hXm hX hf hC (frequently_line Complex.I Complex.I_ne_zero h) s

theorem exp_of_real (hXm : AEMeasurable X μ)
    (hX : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) μ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) {c a b : ℂ}
    (h : ∀ t : ℝ, ∫ ω, f ω * Complex.exp (t * X ω) ∂μ =
      c * Complex.exp (a * (t : ℂ) ^ 2 + b * t)) (s : ℂ) :
    ∫ ω, f ω * Complex.exp (s * X ω) ∂μ = c * Complex.exp (a * s ^ 2 + b * s) :=
  exp_everywhere hXm hX hf hC (frequently_line 1 one_ne_zero fun t => by
    simpa only [mul_one] using h t) s

end IGBlueprint.Lib.N22_1Fin
