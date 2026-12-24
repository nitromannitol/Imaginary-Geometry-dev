import IGBlueprint.Lib.N78_MvaFol
import IGBlueprint.Lib.N78_MwkTop

/-! Node 78.1: `FollowStep`, no hypothesis left (`joinReadStep` of `N78_MwkTop` is put in). -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mva

/-- **`FollowStep`.** -/
theorem followStep : FollowStep := followStep_of N78_Mwk.joinReadStep

end IGBlueprint.Lib.N78_Mva
