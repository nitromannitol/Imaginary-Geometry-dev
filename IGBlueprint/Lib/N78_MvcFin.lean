import IGBlueprint.Lib.N78_MvcAsm
import IGBlueprint.Lib.N78_MvcFul
import IGBlueprint.Lib.N78_MvaFin
import IGBlueprint.Lib.N78_Mvr

/-!
# Node 78.1: `ContSidesStep`

The assembly `contSidesStep_of` with `pathWideStep'`, `raySidesStep` (`N78_Mvr`) and `followStep` (`N78_MvaFin`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint.Lib.N78_Mva

/-- **`ContSidesStep`** in its exact words. -/
theorem contSidesStep : ContSidesStep := contSidesStep_of pathWideStep' N78_Mvr.raySidesStep followStep

end IGBlueprint.Lib.N78_Mvc
