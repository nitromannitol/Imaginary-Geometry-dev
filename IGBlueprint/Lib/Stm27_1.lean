import IGBlueprint.S27ArrivalData
import IGBlueprint.Arrivals
import IGBlueprint.Capacity

/-! The statement of node 27.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 27.1. -/
abbrev n27_1 : Prop :=
  ∀ (k : ℝ) (hk : flowing k),
    (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧
    ShrinkingTrials k

end IGBlueprint.Lib.Stm
