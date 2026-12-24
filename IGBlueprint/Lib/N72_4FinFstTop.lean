import IGBlueprint.Lib.N72_4FinFst
import IGBlueprint.Lib.N72_4FinSev

/-!
# Node 72.4

`n72_4_of`: the whole node, from the open nodes on which 72.3 rests (34.2, 34.3, 34.4, the repaired 25.6, 35.3, 42.2, 46.1 and the clause `Split` of 46.2). `merge`: the merging statement.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **72.4.** -/
theorem n72_4_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : Statement :=
  n72_4_of_first hs h2 h3 h4 h25 h35 h42 h46 Mg.fstAStep

end IGBlueprint.Lib.N72_4Fin
