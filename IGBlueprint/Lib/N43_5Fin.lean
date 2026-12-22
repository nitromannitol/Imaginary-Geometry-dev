import IGBlueprint.S25Interior
import IGBlueprint.WallArrival
import IGBlueprint.Lib.N43_3Fin
import IGBlueprint.Lib.N43_4Fin
import IGBlueprint.Lib.N43_5FinArmA
import IGBlueprint.Lib.N43_5FinPie
import IGBlueprint.Lib.N43_5FinFll

/-!
# Node 43.5

The assembly of the steps, from 25.6, 27.6, 43.3 and 43.4. Of 43.4 only the case `u = z` is used; 33.2 is not used.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

/-- **Node 43.5**: the joint field kernel of the two stopped arms. -/
theorem n43_5 : Statement :=
  have h25 : R25.Repaired25_6 := @IGBlueprint.n25_6
  have h27 : IGBlueprint.Lib.Stm.n27_6 := @IGBlueprint.n27_6
  of_steps N43_3Fin.n43_3_flip N43_4Fin.n43_4 (armStep h25 h27) joinStep oddStep growStep pieceStep uniqStep fillStep

end IGBlueprint.Lib.N43_5Fin
