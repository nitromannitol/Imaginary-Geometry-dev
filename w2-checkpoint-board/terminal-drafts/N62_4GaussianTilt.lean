import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4

/-- Inverse likelihood of a one-dimensional Gaussian translation. -/
def gaussianTilt (b x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-b*x-b^2/2))

theorem measurable_gaussianTilt : Measurable (fun p : ℝ×ℝ => gaussianTilt p.1 p.2) := by
  unfold gaussianTilt
  fun_prop

/-- Weighting a standard normal by the inverse likelihood changes its
mean to the negative shift, with its variance exactly retained. -/
theorem gaussian_withTilt (b : ℝ) :
    (gaussianReal 0 1).withDensity (gaussianTilt b) = gaussianReal (-b) 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [←withDensity_mul volume (measurable_gaussianPDF 0 1)
    (measurable_gaussianTilt.comp (measurable_const.prodMk measurable_id))]
  congr 1
  funext x
  simp only [Pi.mul_apply,gaussianTilt,gaussianPDF]
  rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,sub_neg_eq_add]
  rw [mul_assoc,←Real.exp_add]
  congr 2
  ring

/-- The weighted translation restores the original standard Gaussian. -/
theorem gaussian_tilt_map (b : ℝ) :
    ((gaussianReal 0 1).withDensity (gaussianTilt b)).map (fun x=>x+b)=gaussianReal 0 1 := by
  rw [gaussian_withTilt,gaussianReal_map_add_const,neg_add_cancel]

/-- The inverse likelihood integrates to one for each deterministic
translation. The triangular shift proof applies this fiber by fiber. -/
theorem lintegral_gaussianTilt (b : ℝ) : ∫⁻ x,gaussianTilt b x ∂gaussianReal 0 1=1 := by
  rw [←Measure.withDensity_apply _ MeasurableSet.univ,gaussian_withTilt,measure_univ]

/-- A weighted one-coordinate integral in output coordinates is exactly
an ordinary Gaussian integral. -/
theorem lintegral_gaussianTilt_map (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x,gaussianTilt b x*f (x+b) ∂gaussianReal 0 1 = ∫⁻ x,f x ∂gaussianReal 0 1 := by
  rw [←lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianTilt.comp (measurable_const.prodMk measurable_id))
    (hf.comp (measurable_id.add_const b)),←lintegral_map hf (measurable_id.add_const b),gaussian_tilt_map]

end IGBlueprint.Lib.N62_4
