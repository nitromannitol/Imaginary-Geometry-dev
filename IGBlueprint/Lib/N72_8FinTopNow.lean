import IGBlueprint.Lib.N72_8FinTop
import IGBlueprint.Lib.N72_8FinTsr
import IGBlueprint.Lib.N72_8FinTtl
import IGBlueprint.Lib.N72_8FinTsd
import IGBlueprint.Lib.N72_8FinTla2
import IGBlueprint.Lib.N72_8FinTtc
import IGBlueprint.Lib.N72_8FinTla
import IGBlueprint.Lib.N72_8FinTcs
import IGBlueprint.Lib.N72_8FinTtp
import IGBlueprint.Lib.N72_8FinTteWin
import IGBlueprint.Lib.N72_8FinTlg
import IGBlueprint.Lib.N72_8FinTlm
import IGBlueprint.Lib.N72_8FinThg
import IGBlueprint.Lib.N72_8FinTrs
import IGBlueprint.Lib.N72_8FinTwk
import IGBlueprint.Lib.N72_8FinLnr

/-!
# Nodes 72.8, 72.6 and 72.1 from the ground inputs and the last open parts

`turnSeenT_of_last`: the turned walk at the cut, from `TurnConeE`. All other parts are proved.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

theorem Tp.seenReal : Tsn.SeenReal :=
  Tsn.seenReal_of (N72_2Fin.legal_of_42 h42) (Tp.innerOpen hs h2 h3 h4 h25 h35 h42 h46) (Lnr.landRun hs h2 h3 h4 h25 h35 h42 h46) Tsn.hgtStep Tsn.restStep Tsn.walkStep

theorem Tp.turnSeenT_of_last (hC : Tsn.TurnConeE) : TurnSeenT :=
  Tsn.turnSeenT_of_parts' Tsn.turnLaw Tsn.cutSample Tsn.tubePartner Tsn.localGo Tsn.tubeExists (Ttl.turnPlane_of_parts Ttl.lapStep Ttl.sideStep) hC (Tp.seenReal hs h2 h3 h4 h25 h35 h42 h46)
    (Tsn.landMark hs h2 h3 h4 h25 h35 h42 h46)

end IGBlueprint.Lib.N72_8Fin
