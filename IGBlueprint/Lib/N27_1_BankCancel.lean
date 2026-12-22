import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap

/-! 27.1: cancellation of the old turn. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankCancel (e : Side) {m : ℤ} {B₀ B₁ α β : ℝ}
    (hd : B₁ - B₀ = β - α - e.select 0 π)
    (ho : e.select 0 π + B₀ = fullTurn*m) :
    α + (e.select (0 : ℤ) 1 : ℤ)*fullTurn + B₁ = β + fullTurn*m := by

  cases e <;> simp [Side.select, fullTurn] at hd ho ⊢ <;> linarith

end IGBlueprint.Lib.N27_1
