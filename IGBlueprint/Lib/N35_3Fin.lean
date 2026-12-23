import IGBlueprint.Lib.N35_3FinChd
import IGBlueprint.Lib.N35_3FinStp

/-!
# Node 35.3: the branches to all targets
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N35_3

/-- **Node 35.3.** -/
theorem n35_3 : Stm.n35_3 := n35_3_of_step step35

end IGBlueprint.Lib.N35_3
