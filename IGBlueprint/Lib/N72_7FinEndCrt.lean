import IGBlueprint.Lib.N72_7FinCcpAsm
import IGBlueprint.Lib.N72_7FinCcgAsm
import IGBlueprint.Lib.N72_7FinCcf
import IGBlueprint.Lib.N72_7FinCcc
import IGBlueprint.Lib.N72_7FinCcnNear
import IGBlueprint.Lib.N72_7FinCcb
import IGBlueprint.Lib.N72_7FinCwaTip

/-!
# Node 72.7: `CapStep`, `CornerStep` and `CriticalStep`, proved
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin

theorem capStep : CapStep := capStep_of Ccg.ccpPic ccpField ccpCut ccpNear ccpBank

/-- The bank is at a corner at the start of the lap at the critical weight. -/
theorem cornerStep : CornerStep := cornerStep_of_ae (wallAe_of tipSide wallSide) capStep

/-- **The passage at the start of the lap at the critical weight.** -/
theorem criticalStep : CriticalStep := criticalStep_of cornerStep

end IGBlueprint.Lib.N72_7Fin
