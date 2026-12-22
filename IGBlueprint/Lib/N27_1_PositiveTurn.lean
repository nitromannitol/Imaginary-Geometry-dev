import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn

/-! 27.1: an argument of a positive number is a whole number of turns. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem PositiveTurn {a r : ℝ} (hr : 0 < r) (ha : ArgOf a (r : ℂ)) :
    ∃ m : ℤ, a = fullTurn*m := by

  have h0 : ArgOf 0 (r : ℂ) := ⟨Complex.ofReal_ne_zero.2 hr.ne', by
    simp [cis, Complex.norm_real, abs_of_pos hr]⟩
  obtain ⟨m, hm⟩ := ArcTurn.argOf_sub ha h0
  rw [sub_zero] at hm
  exact ⟨m, by rw [hm, mul_comm]⟩

end IGBlueprint.Lib.N27_1
