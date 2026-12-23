import IGBlueprint.Lib.Stm32_3
import IGBlueprint.Lib.N32_3FinOf
import IGBlueprint.Lib.N32_3FinSpE

/-!
# Node 32.3: recovery of both directed frontiers of the plane contour from the rays
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N32_3Fin

/-- **32.3.** -/
theorem n32_3 : IGBlueprint.Lib.Stm.n32_3 := n32_3_of N32_3FinSp.splitStep

end IGBlueprint.Lib.N32_3Fin
