import IGBlueprint.Lib.N51_3FinShp
import IGBlueprint.Lib.N51_3FinLis
import IGBlueprint.Lib.N51_3FinPhy
import IGBlueprint.Lib.N51_3FinChd
import IGBlueprint.Lib.N51_3FinInp
import IGBlueprint.Lib.N51_3FinNst

/-!
# Node 51.3, "Continuous tour and erasures"

`n51_3_of`: the statement (`Statement`), from 36.2 (`Repaired36_2`), 35.3 (`Open35_3`) and 49.2 (`Stm49_2`). 43.4 is not used; 51.1 and 51.2 are proved from 35.3 and 49.2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 51.3.** -/
theorem n51_3_of (h36 : N36_2Fin.Repaired36_2) (h35 : Open35_3) (h49 : Stm49_2) : Statement :=
  n51_3_steps branchStep (suffixStep branchStep) placeStep denseStep insertStep listStep uniqueStep measStep (shapeStep (rootBlocks h36 h35 h49)) projStep recStep physStep
    chordStep chordOne (inputs_of h35 h49)

end IGBlueprint.Lib.N51_3Fin
