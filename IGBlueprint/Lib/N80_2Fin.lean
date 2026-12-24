import IGBlueprint.Lib.N80_2FinRoot
import IGBlueprint.Lib.N80_2FinMean
import IGBlueprint.Lib.N80_2FinVar
import IGBlueprint.Lib.N80_2FinConv

/-!
# Node 80.2

`Stm80_2` is the exact text of the node `IGBlueprint.n80_2`; `Root802.T79_1` and `Root802.T80_1` are the exact texts of 79.1 and 80.1. The module of the
node is not imported here, so that it can import this file.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N80_2Fin

/-- The text of node 80.2. -/
def Stm80_2 : Prop := Root802.T80_2

/-- **Node 80.2** from 79.1 and 80.1. -/
theorem n80_2_of (h791 : Root802.T79_1) (h801 : Root802.T80_1) : Stm80_2 :=
  Root802.n80_2_root h791 h801 Root802.pieceConv Root802.pieceMean Root802.pieceVar

end IGBlueprint.Lib.N80_2Fin
