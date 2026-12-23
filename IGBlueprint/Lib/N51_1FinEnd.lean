import IGBlueprint.Lib.N51_1FinFar
import IGBlueprint.Lib.N51_1FinRotAsm
import IGBlueprint.Lib.N51_1FinTreGeo
import IGBlueprint.Lib.N51_1FinTreMea
import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N51_1FinTreLim

/-!
# Node 51.1: the assembly with the proved steps

`statement_of_three`: 51.1 from `SameStep`, `FieldStep`, `KernStep` and the inputs 35.3 and 49.2. It is conditional on these three steps;
when they are proved, `n51_1_of h35 h49 := statement_of_three sameStep fieldStep kernStep h35 h49` is the result of the node.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N51_1Fin

/-- **51.1 from the three steps which are left.** -/
theorem statement_of_three (sS : SameStep) (sG : FieldStep) (sK : KernStep) (h35 : Open35_3) (h49 : Stm49_2) : Statement :=
  statement_of_rot treeStep markStep sS pastStep branchStep codeStep treeMeas lawStep (farStep sS) sG sK h35 h49

end IGBlueprint.Lib.N51_1Fin
