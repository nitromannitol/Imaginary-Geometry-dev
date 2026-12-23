import IGBlueprint.Lib.N80_3FinColAsm
import IGBlueprint.Lib.Steps79

/-!
# `CollarStep` of node 80.3 with the lines of 79.1 as hypothesis

The fourth clause of `linesGiven` is `UniqueStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Col

open IGBlueprint

/-- **`UniqueStep`** from the lines of 79.1. -/
theorem uniqueStep_of (hL : ∀ p : PairParameters, p.good → ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : UniqueStep := by
  intro p I hp hI hs _
  filter_upwards [(hL p hp I hI hs).2.2.2.1] with h hh A B
  exact hh false A B

/-- **`CollarStep`** from 79.1, its lines, and the six other parts. -/
theorem collarStep_of_lines (h79 : Open79_1)
    (hL : ∀ p : PairParameters, p.good → ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hChart : ChartStep) (hField : FieldStep) (hLocal : LocalStep) (hFollow : FollowStep) (hMark : MarkStep) (hGrow : GrowStep) :
    CollarStep :=
  collarStep_of h79 hChart hField hLocal hFollow (uniqueStep_of hL) hMark hGrow

end IGBlueprint.Lib.N80_3Fin.Col
