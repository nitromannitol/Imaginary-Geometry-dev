import IGBlueprint.Lib.N65_1Fin
import IGBlueprint.Lib.N65_1FinArmAsm

/-!
# Node 65.1: the final theorem

`n65_1_of` puts `armStep` into the assembly of `N65_1Fin`. Inputs: 35.3, 47.2, 57.2, 63.7.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib


/-- **65.1** with the additional clauses of `Strong`. -/
theorem strong_fin (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) : Strong :=
  strong_of_arm armStep h35 h47 h57 h63

/-- **65.1**. -/
theorem n65_1_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) : N65_2Fin.Open65_1 :=
  open65_1_of_arm armStep h35 h47 h57 h63

end IGBlueprint.Lib.N65_1Fin
