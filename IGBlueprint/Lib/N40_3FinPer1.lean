import IGBlueprint.Lib.N40_3FinRetTop
import IGBlueprint.Lib.N40_3FinRecruit

/-!
# Node 40.3 from its last open part
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N40_3Fin

/-- **Node 40.3** from `PersistPart`. -/
theorem n40_3_of_persist (h : PersistPart) : Repaired40_3 := n40_3_of_strand recruitPart h

end IGBlueprint.Lib.N40_3Fin
