import IGBlueprint.Lib.N78_MvtAsm
import IGBlueprint.Lib.N78_MvqEnd

/-!
# Node 78.1: `LinesValuedOnce`

`linesValuedOnce_of` with `N78_Mvq.cornerStep`: nothing is assumed.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mvt

/-- **`LinesValuedOnce`.** -/
theorem linesValuedOnce : IGBlueprint.E3.LinesValuedOnce := linesValuedOnce_of N78_Mvq.cornerStep

end IGBlueprint.Lib.N78_Mvt
