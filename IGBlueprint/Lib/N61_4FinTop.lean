import IGBlueprint.Lib.Stm61_4
import IGBlueprint.Lib.N61_4FinAsm
import IGBlueprint.Lib.N61_4FinGrm
import IGBlueprint.Lib.N61_4FinMee
import IGBlueprint.Lib.N61_4FinSide
import IGBlueprint.Lib.N61_4FinAna
import IGBlueprint.Lib.N61_4FinBrs
import IGBlueprint.Lib.N61_4FinMov

/-!
# Node 61.4 from `PieceFresh`

All six steps are proved. The only hypothesis is `PieceFresh`, a step of the proof of 47.2.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N61_4Fin

/-- **61.4** from the strong form of `PieceStep` of 47.2. -/
theorem n61_4_of_fresh (h : N47_2Fin.PieceFresh) : IGBlueprint.Lib.Stm.n61_4 :=
  n61_4_from (germStep h) meetStep sideStep analyticStep brownStep moveStep

end IGBlueprint.Lib.N61_4Fin
