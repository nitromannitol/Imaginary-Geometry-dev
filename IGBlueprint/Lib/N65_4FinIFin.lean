import IGBlueprint.Lib.N65_4FinIMee
import IGBlueprint.Lib.N65_4FinC4

/-!
# Node 65.4: `RideStep`

`rideStep`: at interior points the banks run along the rays of a dense list. The hypotheses are 35.3, 47.2, the first clause of 50.2, 63.7 (`N66_3Fin.Inp`), 65.1 in the strong
form (`N65_1Fin.Strong`) and 65.3 (`N65_3Fin.Statement`).
-/

namespace IGBlueprint.Lib.N65_4Fin

/-- **`RideStep`.** -/
theorem rideStep (hi : N66_3Fin.Inp) (h651 : N65_1Fin.Strong) (h653 : N65_3Fin.Statement) : RideStep :=
  rideStep_of_contact hi h651 h653 (contactStep_of hi h651)

end IGBlueprint.Lib.N65_4Fin
