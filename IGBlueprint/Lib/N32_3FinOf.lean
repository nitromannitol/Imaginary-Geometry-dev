import IGBlueprint.Lib.Stm32_3
import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N32_3FinPa
import IGBlueprint.Lib.N32_3FinSi
import IGBlueprint.Lib.N32_3FinCf
import IGBlueprint.Lib.N32_3FinKe
import IGBlueprint.Lib.N32_3FinSpC

/-!
# Node 32.3 from the step `SplitStep`

All the other steps are proved: `sideStep`, `pastStep`, `measStep`, `codeStep`, `confineStep`, `halfStep`, `kernelStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N32_3Fin

/-- The frozen statement of 32.3 from the one step about an event which is read on one side only. -/
theorem n32_3_of (h : SplitStep) : IGBlueprint.Lib.Stm.n32_3 :=
  n32_3_asm sideStep pastStep measStep codeStep confineStep h N32_3FinSp.halfStep kernelStep

end IGBlueprint.Lib.N32_3Fin
