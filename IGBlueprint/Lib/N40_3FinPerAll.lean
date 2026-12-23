import IGBlueprint.Lib.N40_3FinPer1
import IGBlueprint.Lib.N40_3FinPersist

/-!
# Node 40.3: confinement through a switch at contact

`n40_3_rep`: node 40.3 (`Repaired40_3`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N40_3Fin

/-- **Node 40.3**,. -/
theorem n40_3_rep : Repaired40_3 := n40_3_of_persist persistPart

end IGBlueprint.Lib.N40_3Fin
