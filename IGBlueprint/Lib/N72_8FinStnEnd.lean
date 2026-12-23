import IGBlueprint.Lib.N72_7FinEndAbv
import IGBlueprint.Lib.N72_8FinStn
import IGBlueprint.Lib.N72_8FinStnRaw

/-!
# Node 72.8: `StartRun`, proved
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_8Fin.Stn

theorem startRun_of (h : N72_7Fin.AbsBankN) : Inn.StartRun := startRun_of_raw (startRaw_of h)

/-- **The first bank follows a walk at the start of the lap.** -/
theorem startRun : Inn.StartRun := startRun_of N72_7Fin.absBankN

end IGBlueprint.Lib.N72_8Fin.Stn
