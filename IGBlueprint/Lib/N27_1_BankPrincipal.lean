import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap

/-! 27.1: the bank angle is the principal argument off the bank. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def bankAngle (e : Side) (z : ℂ) : ℝ :=
  e.sign * Real.arccos (z.re / ‖z‖)

theorem BankPrincipal {e : Side} {z : ℂ} (hz : 0 < e.sign * z.im) :
    bankAngle e z = z.arg ∧ Flattening.halfArg e z = z.arg := by

  cases e
  · have h : z.im < 0 := by
      simp only [Side.sign] at hz
      linarith
    refine ⟨?_, N27_2.halfArg_eq _ h.ne⟩
    rw [bankAngle, Complex.arg_of_im_neg h]
    simp [Side.sign]
  · have h : 0 < z.im := by
      simp only [Side.sign] at hz
      linarith
    refine ⟨?_, N27_2.halfArg_eq _ h.ne'⟩
    rw [bankAngle, Complex.arg_of_im_pos h]
    simp [Side.sign]

end IGBlueprint.Lib.N27_1
