import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity and differentiation of a smooth row average over a
compact interval, for the planar mesh-square Poincaré proof. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N30_2ParameterIntegral

/-- Integrating a jointly continuous function over a fixed compact
real interval gives a continuous function of the other variable. -/
theorem continuous_row {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {a b : ℝ} (hab : a ≤ b) : Continuous (fun y => ∫ x in a..b, f y x) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume) hf (isCompact_Icc (a := a) (b := b))
  convert h using 1
  ext y
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]

/-- A jointly continuous derivative may be integrated on the compact
row to differentiate the integral in its other coordinate. -/
theorem hasDerivAt_row {f d : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hd : Continuous (Function.uncurry d)) (hder : ∀ y x, HasDerivAt (fun r => f r x) (d y x) y)
    {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    HasDerivAt (fun r => ∫ x in a..b, f r x) (∫ x in a..b, d y x) y := by
  let μ := volume.restrict (Icc a b)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall y 1).prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
    hd.norm.continuousOn
  have hbound : ∀ᵐ x ∂μ, ∀ r ∈ ball y 1, ‖d r x‖ ≤ C := by
    have hx : ∀ᵐ x ∂μ, x ∈ Icc a b := ae_restrict_mem measurableSet_Icc
    filter_upwards [hx] with x hx r hr
    exact hC (mem_image_of_mem (fun p : ℝ × ℝ => ‖d p.1 p.2‖)
      (show (r,x) ∈ closedBall y 1 ×ˢ Icc a b from ⟨ball_subset_closedBall hr,hx⟩))
  have hfc (r : ℝ) : Continuous (f r) := hf.comp (continuous_const.prodMk continuous_id)
  have hdc : Continuous (d y) := hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨-,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := f) (F' := d) (s := ball y 1) (bound := fun _ => C)
    (ball_mem_nhds y one_pos) (Eventually.of_forall fun r => (hfc r).aestronglyMeasurable)
    ((hfc y).continuousOn.integrableOn_Icc) hdc.aestronglyMeasurable hbound
    (integrableOn_const isCompact_Icc.measure_ne_top) (Eventually.of_forall fun x r _ => hder r x)
  have he : (fun r => ∫ x in a..b, f r x) = fun r => ∫ x, f r x ∂μ := by
    funext r
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  have he' : (∫ x in a..b, d y x) = ∫ x, d y x ∂μ := by
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  rw [he,he']
  exact h

end IGBlueprint.Lib.N30_2ParameterIntegral
