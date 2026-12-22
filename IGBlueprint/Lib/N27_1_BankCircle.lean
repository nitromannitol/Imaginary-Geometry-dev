import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankPrincipal
import IGBlueprint.Lib.N27_1_BankReal

/-! 27.1: the bank angle and the argument agree on the circle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankCircle (e : Side) {z : ℂ} (hn : z ≠ 0) (hz : 0 ≤ e.sign * z.im) :
    Circle.exp (bankAngle e z) = Circle.exp z.arg := by

  rcases hz.lt_or_eq with h | h
  · rw [(BankPrincipal h).1]
  · have h0 : e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]
    have him : z.im = 0 := (mul_eq_zero.1 h.symm).resolve_left h0
    have e1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hr : z.re ≠ 0 := fun hz0 => hn (by rw [e1, hz0, Complex.ofReal_zero])
    rw [e1, BankReal e hr]
    split_ifs with hlt
    · rw [Complex.arg_ofReal_of_neg hlt]
      cases e
      · refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
        simp only [Side.sign]
        push_cast
        ring
      · simp [Side.sign]
    · rw [Complex.arg_ofReal_of_nonneg (not_lt.1 hlt)]

end IGBlueprint.Lib.N27_1
