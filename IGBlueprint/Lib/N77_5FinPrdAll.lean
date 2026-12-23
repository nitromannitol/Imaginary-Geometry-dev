import IGBlueprint.Lib.N77_5FinPrdAsm
import IGBlueprint.Lib.N77_5FinPrdCln
import IGBlueprint.Lib.N77_5FinPrdFlwEnds
import IGBlueprint.Lib.N77_5FinPrdFgo
import IGBlueprint.Lib.N77_5FinPrdSgo
import IGBlueprint.Lib.N77_5FinPrdSlw

/-!
# 77.5, step S3: the product clause

`support_goal`: the two exterior parts and the pockets are independent up to null sets, for every pair of ribbons between the stubs.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N77_5FinPrd

/-- **The product clause of 77.5.** -/
theorem support_goal : Goal := goal_of cleanStep Flw.firstLaw firstGeo secondLaw secondGeo

end IGBlueprint.Lib.N77_5FinPrd
