import IGBlueprint.Lib.Stm56_8
import IGBlueprint.Lib.N56_8FinAsm
import IGBlueprint.Lib.N56_8FinHlf
import IGBlueprint.Lib.N56_8FinPln
import IGBlueprint.Lib.N56_8FinRed
import IGBlueprint.Lib.N56_8FinRid

/-!
# Node 56.8: intersection dimension at variance two

`n56_8` has the type of the frozen statement and no hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N56_8Fin

theorem n56_8 : IGBlueprint.Lib.Stm.n56_8 :=
  assembly (half_of_plane planeStep) rideStep lineStep deadStep

end IGBlueprint.Lib.N56_8Fin
