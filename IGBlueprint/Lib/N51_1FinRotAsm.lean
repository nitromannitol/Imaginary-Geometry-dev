import IGBlueprint.Lib.N51_1FinRotDet
import IGBlueprint.Lib.N51_1FinRotBlk

/-!
# Node 51.1: the assembly without the steps on fillings and area

`statement_of_rot`: 51.1 from the steps on the branches, the measurability, the Gaussian steps and `KernStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N51_1Fin

/-- **51.1 from the remaining steps.** -/
theorem statement_of_rot (sT : TreeStep) (sM : MarkStep) (sS : SameStep) (sP : PastStep) (sR : BranchStep) (sC : CodeStep) (sB : TreeMeas)
    (sL : LawStep) (sF : FarStep) (sG : FieldStep) (sK : KernStep) (h35 : Open35_3) (h49 : Stm49_2) : Statement :=
  statement_of sT sM sS sP sR sC sB sL sF sG (blockStep sL sS sM sC) (rootStep sL sM sC) sK areaStep chartArea skelStep h35 h49

end IGBlueprint.Lib.N51_1Fin
