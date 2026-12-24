import IGBlueprint.Lib.N63_3FinAsm
import IGBlueprint.Lib.N63_3FinABnk
import IGBlueprint.Lib.N63_3FinASwi
import IGBlueprint.Lib.N63_3FinARec
import IGBlueprint.Lib.N63_3FinPin
import IGBlueprint.Lib.N63_3FinRet
import IGBlueprint.Lib.N63_3FinKps
import IGBlueprint.Lib.N63_3FinJSte
import IGBlueprint.Lib.N63_3FinCLnd
import IGBlueprint.Lib.N63_3FinCCor
import IGBlueprint.Lib.N63_3FinCOrd
import IGBlueprint.Lib.N63_3FinBStp

/-!
# Node 63.3: unweighted radial banks from physical returns

`n63_3_of`: the statement from 34.4 and 35.3 (`Inp`), the first clause of 50.2, 62.6 and the repaired 25.6.
-/

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint

/-- **Node 63.3** from its inputs. -/
theorem n63_3_of (R25 : N43_2Fin.R25.Repaired25_6) (I : Inp) (h50 : N57_2Fin.Used50_2) (h626 : N62_6Fin.Goal62_6) : Goal :=
  goal_of bankStep planeStep switchStep recordStep (returnStep_of R25) (copyStep_of R25) (jointStep R25) (landStep R25) (againstStep R25)
    (orderStep R25) (launchStep R25) (freshStep R25) I h50 h626

end IGBlueprint.Lib.N63_3Fin
