import IGBlueprint.Lib.N4_1DriverCorrection

/-! The time velocity in the original capacity extends holomorphically
through the driver. At a moving shared mark the spatial derivative term
cancels the transport by the original force equation. -/
set_option autoImplicit false
noncomputable section
open Set Metric
namespace IGBlueprint.Lib.N4_1

def chartVelocity (f : ℂ → ℂ) (w z : ℂ) : ℂ :=
  -2 * (deriv f w * driverCorrection f w z + dslope (deriv f) w z)

theorem holomorphic_chartVelocity {O : Set ℂ} {f : ℂ → ℂ} {w : ℂ}
    (ho : IsOpen O) (hw : w ∈ O) (hf : DifferentiableOn ℂ f O)
    (hi : InjOn f O) (ha : deriv f w ≠ 0) :
    DifferentiableOn ℂ (chartVelocity f w) O := by
  have slope := (Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr hf
  have hn : DifferentiableOn ℂ (driverCorrection f w) O :=
    ((Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr slope).div slope
      (fun _ hz => dslope_ne_zero hi hw ha hz)
  exact (differentiableOn_const (-2 : ℂ)).mul (((differentiableOn_const (deriv f w)).mul hn).add
    ((Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr (hf.deriv ho)))

theorem chartVelocity_driver {w : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball w r)) (hr : 0 < r) (ha : deriv f w ≠ 0) :
    chartVelocity f w w = -3 * deriv (deriv f) w := by
  rw [chartVelocity,correction_diag hf hr,dslope_same]
  field_simp
  ring

theorem chartVelocity_force {w z : ℂ} {f : ℂ → ℂ} (h : w ≠ z) (hi : f w ≠ f z) :
    chartVelocity f w z + deriv f z * (2 / (z-w)) =
      deriv f w ^ 2 * (2 / (f z - f w)) := by
  rw [chartVelocity,correction_off h hi,dslope_of_ne _ h.symm,slope_def_field,
    ← neg_sub z w,← neg_sub (f z) (f w),div_neg,div_neg]
  ring

theorem chartVelocity_off {w z : ℂ} {f : ℂ → ℂ} (h : w ≠ z) (hi : f w ≠ f z) :
    chartVelocity f w z = 2 * deriv f w ^ 2 / (f z - f w) - 2 * deriv f z / (z-w) := by
  linear_combination chartVelocity_force h hi

end IGBlueprint.Lib.N4_1
