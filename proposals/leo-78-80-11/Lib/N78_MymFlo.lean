import IGBlueprint.Lib.N78_MylFlo
import IGBlueprint.Lib.N78_MwdTop
import IGBlueprint.Lib.N78_MymFin

/-!
# Node 78.1: the text of `cx_flow`

**`cxFlow`**: `CxFlow` from `N78_Mwd.twinStep` and `fitStep`, by the assembly `E3.cxFlow_of`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mym

/-- **The text of `cx_flow`**. -/
theorem cxFlow : N78_Muf.CxFlow := E3.cxFlow_of N78_Mwd.twinStep fitStep

end IGBlueprint.Lib.N78_Mym
