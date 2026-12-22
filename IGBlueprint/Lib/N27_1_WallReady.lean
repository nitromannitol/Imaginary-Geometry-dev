import IGBlueprint.Lib.N27_1_WallOrder
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 203: the wall word can be launched. -/
theorem WallReady {e : Side} {y k : ℝ} (hy : y ∈ e.ray) :
    (wallWord k e y).ready ∧ (∀ s, (wallWord k e y).cum s 0 = 0) := by
  have h2 : y/2 ≠ 0 := div_ne_zero (wallPoint_ne hy) two_ne_zero
  refine N4_6.ready_of_away (WallOrder hy).1 ?_
  intro s p hp
  have hp' : p = (y/2, k-4) := by
    cases e <;> cases s <;> simp [wallWord, Word.one, Word.atSide, Side.select] at hp <;> exact hp
  rw [hp']
  exact h2

end IGBlueprint.Lib.N27_1
