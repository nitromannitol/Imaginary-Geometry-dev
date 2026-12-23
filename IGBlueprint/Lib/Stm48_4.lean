import IGBlueprint.S48ConcatData
import IGBlueprint.LowConcat

/-! The statement of node 48.4 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 48.4. -/
abbrev n48_4 : Prop :=
  ∀ (K : ℝ) (u : ℂ) (hK : narrow K),
    ordinaryCells K u

end IGBlueprint.Lib.Stm
