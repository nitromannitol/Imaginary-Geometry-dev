import IGBlueprint.Lib.N78_MzqEnd
import IGBlueprint.Lib.N78_MyuObs
import IGBlueprint.Lib.N78_Mze

/-!
# Node 78.1, `SeenStep`

`seenStep : SeenStep`: on a witness the data, the held crossing and the prefix are a measurable function of the record, the rest of the moving crossing a measurable function of
the record and of the rest of the boundary line; a flow line of the last chamber is the same curve in the lens and in the strip, and arrives when it lands.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mzq

/-- **`SeenStep`.** -/
theorem seenStep : N78_Mzf.SeenStep := seenStep_of N78_Myu.obsStepJ N78_Mze.edgeStepJ

end IGBlueprint.Lib.N78_Mzq
