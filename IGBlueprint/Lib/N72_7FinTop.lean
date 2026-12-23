import IGBlueprint.Lib.N72_7FinEndFlk
import IGBlueprint.Lib.N72_7FinEndAbv
import IGBlueprint.Lib.N72_7FinEndCrt
import IGBlueprint.Lib.N72_7FinAsm
import IGBlueprint.Lib.N72_7FinKfa
import IGBlueprint.Lib.N72_7FinKmo
import IGBlueprint.Lib.N72_7FinKmh
import IGBlueprint.Lib.N72_7FinKls
import IGBlueprint.Lib.N72_7FinKsi
import IGBlueprint.Lib.N72_7FinKsu
import IGBlueprint.Lib.N72_7FinKgr
import IGBlueprint.Lib.N72_7FinKme
import IGBlueprint.Lib.N72_7FinKlpLin
import IGBlueprint.Lib.N72_8FinFts

/-!
# Node 72.7 from the nodes 25.6, 33.2, 34.2, 34.3, 34.4, 35.3, 42.2 and 46.1

**`n72_7_of`** is the exact text of the node. Its three parts are the foot (`footStep_of_open`), the banks above the critical weight (`aboveStep`), and the critical weight (`criticalStep`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin

/-- **At the critical weight, if the copy of the foot is visited before the foot.** -/
theorem flankA (h42 : N72_2Fin.Open42_2L) : Kfl.FlankA := Kfa.flankA_of h42 Kmo.misLo Kmh.misHi Kls.landStep

/-- **The side of the path at the foot.** -/
theorem sideP (h42 : N72_2Fin.Open42_2L) : Fkr.SideP := Ksi.sideP_of_parts h42 Ksu.survP Ksi.Kgr.gridP Ksi.meetP Klp.lineP

/-- **72.7** from the nodes which it uses. -/
theorem n72_7_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : Statement :=
  have hL := N72_8Fin.Fts.stripLaw_of_nodes hs h2 h3 h4 h25 h35 h42 h46
  have hO := N72_2Fin.legal_of_42 h42
  statement_of_parts hs h2 h3 h4 h25 h35 h42 h46 (N72_8Fin.Fts.footStep_of_open hO hL (flankStep hO hL) (flankA hO) (flankB hO) (sideP hO)) aboveStep criticalStep

end IGBlueprint.Lib.N72_7Fin
