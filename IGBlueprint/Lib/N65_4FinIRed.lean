import IGBlueprint.Lib.N65_4FinIAsm
import IGBlueprint.Lib.N65_4FinIPth
import IGBlueprint.Lib.N65_4FinJ2
import IGBlueprint.Lib.N65_4FinK1
import IGBlueprint.Lib.N65_4FinK3

/-!
# Node 65.4, `RideStep`: what is left

`rideStep_of_meet`: `RideStep` from `MeetStep`, 65.3 and the inputs 35.3, 47.2, `Used50_2`, 63.7 (`N66_3Fin.Inp`). All other steps are proved.
-/

namespace IGBlueprint.Lib.N65_4Fin

theorem rideStep_of_meet (hi : N66_3Fin.Inp) (h65 : N65_3Fin.Statement) (hM : MeetStep) : RideStep :=
  have hL := lowStep hi.h35
  rideStep_of ⟨splitStep_of hi hL, pushStep_of hi.h35, hM, jointStep_of hi h65, oldStep_of hi, leaveStep hi, pathStep_of hi, dropStep hi.h35, hL⟩

end IGBlueprint.Lib.N65_4Fin
