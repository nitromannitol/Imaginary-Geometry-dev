import IGBlueprint.Lib.N72_4FinAll
import IGBlueprint.Lib.N72_4FinFla
import IGBlueprint.Lib.N72_4FinPex
import IGBlueprint.Lib.N72_4FinChwAll
import IGBlueprint.Lib.N72_4FinVieLat
import IGBlueprint.Lib.N72_4FinViz
import IGBlueprint.Lib.N72_4FinCay
import IGBlueprint.Lib.N72_4FinCarTai

/-!
# Node 72.4 from the first contact

`n72_4_of_first`: 72.4 follows from the part `FstAStep` (the first contact) and from the nodes on which 72.3 rests.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **72.4 from the first contact.** -/
theorem n72_4_of_first (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) (p5 : Mg.FstAStep) : Statement :=
  n72_4_of_parts hs h2 h3 h4 h25 h35 h42 h46 Mg.flatStep Pex.prbExStep Mg.chdStep Mg.laterStep p5 Mg.fstBStep Mg.carryStep Mg.tailStep

end IGBlueprint.Lib.N72_4Fin
