import IGBlueprint.Lib.N72_8FinTopNow
import IGBlueprint.Lib.N72_8FinTtcAsm

/-!
# Node 72.8: the turned walk at the cut, from the ground inputs

`Ttc.turnSeenT`: `TurnSeenT` with `turnConeS` in the place of `TurnConeE` (assembly `turnSeenT_of_parts2`); the other eight parts are the proved ones of `N72_8FinTopNow`. No part is left open.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib

theorem Ttc.turnSeenT (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : TurnSeenT :=
  Ttc.turnSeenT_of_parts2 Tsn.turnLaw Tsn.cutSample Tsn.tubePartner Tsn.localGo Tsn.tubeExists (Ttl.turnPlane_of_parts Ttl.lapStep Ttl.sideStep) Ttc.turnConeS
    (Tp.seenReal hs h2 h3 h4 h25 h35 h42 h46) (Tsn.landMark hs h2 h3 h4 h25 h35 h42 h46)

end IGBlueprint.Lib.N72_8Fin
