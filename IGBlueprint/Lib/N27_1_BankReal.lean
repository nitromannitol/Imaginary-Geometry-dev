import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankPrincipal

/-! 27.1: the bank angle of a nonzero real number. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankReal (e : Side) {r : ℝ} (hr : r ≠ 0) :
    bankAngle e (r : ℂ) = if r < 0 then e.sign * π else 0 := by

  rw [bankAngle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_of_neg h, div_neg, div_self hr, Real.arccos_neg_one]
  · rw [abs_of_nonneg (not_lt.1 h), div_self hr, Real.arccos_one, mul_zero]

end IGBlueprint.Lib.N27_1
