import IGBlueprint.Lib.N79_1DluRoot
import IGBlueprint.Lib.N79_1DltTop
import IGBlueprint.Lib.N79_1DlwTop

/-!
# Node 79.1: `StepTransfer` and the two edge statements as leaves of the root

`stepTransfer` has no open part: `RestartCut`, `StepMeas` and the two facts on the tails of line 2 are proved.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlu

open IGBlueprint

/-- **`StepTransfer`** for good parameters for which the cuts have their lines. -/
theorem stepTransfer (p : PairParameters) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) :
    Root79Line2.StepTransfer p :=
  N79_1Dkm.stepTransfer_of_meas p hp hL (N79_1Dlt.stepMeas p hp hL)

/-- `EdgeHeights` in the form of the root. -/
theorem edgeHeights_good : N79_1Dkm.AtGood Root79Line2.EdgeHeights := fun p _ _ => N79_1Dlw.edgeHeights p

/-- `EdgeSides` in the form of the root. -/
theorem edgeSides_good : N79_1Dkm.AtGood Root79Line2.EdgeSides := fun p _ _ => N79_1Dlw.edgeSides p

end IGBlueprint.Lib.N79_1Dlu
