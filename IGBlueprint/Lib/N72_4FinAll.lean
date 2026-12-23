import IGBlueprint.Lib.N72_4FinMrgAsm
import IGBlueprint.Lib.N72_4FinLnd
import IGBlueprint.Lib.N72_4FinUse
import IGBlueprint.Lib.N72_4FinUsePrf
import IGBlueprint.Lib.N72_4FinPrb

/-!
# Node 72.4: the assembly

`n72_4_of_parts`: 72.4 follows from the eight parts of the merging statement (`N72_4FinMrgPts`) and from the nodes on which 72.3 rests.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **72.4 from the merging statement.** -/
theorem n72_4_of_mrg (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) (hM : Merge) : Statement :=
  n72_4_of_merge hs h2 h3 h4 h25 h35 h42 h46 u1 u2 (fun hM _ => u3_of rst hM) hM

/-- **72.4 from the eight parts.** -/
theorem n72_4_of_parts (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (p1 : Mg.FlatStep) (p2 : Mg.PrbExStep) (p3 : Mg.ChdStep) (p4 : Mg.LaterStep) (p5 : Mg.FstAStep) (p6 : Mg.FstBStep) (p7 : Mg.CarryStep) (p8 : Mg.TailStep) :
    Statement :=
  n72_4_of_mrg hs h2 h3 h4 h25 h35 h42 h46
    (Mg.merge_of_parts (N72_3Fin.Roo.stripLaw_of (N72_3Fin.Roo.highLaw_of hs h2 h25 h35 h42 h46) (N72_3Fin.Roo.lowLaw_of hs h2 h3 h4 h35)) p1 p2 p3 p4 p5 p6 p7 p8)

end IGBlueprint.Lib.N72_4Fin
