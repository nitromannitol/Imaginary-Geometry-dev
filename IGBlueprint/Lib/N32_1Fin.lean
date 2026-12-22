import IGBlueprint.Lib.Stm32_1
import IGBlueprint.Lib.N32_1FinAsm
import IGBlueprint.Lib.N32_1FinBr
import IGBlueprint.Lib.N32_1FinWorld
import IGBlueprint.Lib.N32_1FinNe
import IGBlueprint.Lib.N32_1FinCd

/-!
# Node 32.1: the order of the seeds

`n32_1`: the frozen statement, from the twelve steps of `N32_1FinDefs` and the assembly `n32_1_asm`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N32_1Fin

/-- **Node 32.1.** The frozen statement. -/
theorem n32_1 : IGBlueprint.Lib.Stm.n32_1 :=
  n32_1_asm antiStep transStep shiftStep rightStep betweenStep farStep windStep boundStep bracketStep worldStep netsStep
    codeStep

end IGBlueprint.Lib.N32_1Fin
