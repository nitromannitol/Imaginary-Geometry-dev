import IGBlueprint.Lib.Stm37_4
import IGBlueprint.Lib.N37_4FinSys
import IGBlueprint.Lib.N37_4FinPsI
import IGBlueprint.Lib.N37_4FinVst
import IGBlueprint.Lib.N37_4FinHol
import IGBlueprint.Lib.N37_4FinFld
import IGBlueprint.Lib.N37_4FinGrpJn

/-!
# Node 37.4: what is left

`n37_4_rest`: the statement of the node, conditional on the seven steps which are its hypotheses. The other six steps (`FaceStep`, `PassStep`,
`ViewStep`, `HoleStep`, `FieldStep`, `JoinStep`) are proved. This is a reduction, not a proof of the node.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib

/-- **The node from the open steps.** -/
theorem n37_4_rest (hMeas : MeasStep) (hChord : ChordStep) (hLens : LensStep) (hLocal : LocalStep) (hSeal : SealStep) (hBank : BankStep)
    (hTip : TipStep) : IGBlueprint.Lib.Stm.n37_4 :=
  n37_4_from faceStep passStep viewStep holeStep hChord (joinStep passStep) hMeas fieldStep hLens hLocal hSeal hBank hTip

end IGBlueprint.Lib.N37_4Fin
