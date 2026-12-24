import IGBlueprint.Lib.N78_MucSuc
import IGBlueprint.Lib.N78_MhdWrd

/-! # Node 78.1: `seen_success` in the words of `N78_MhdWrd` -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Muc

/-- **`SeenSuccess`**: on a success the crossing read from the full path is the crossing of the trial. -/
theorem seenSuccess : N78_Mhd.SeenSuccess := fun _ _ hp hP _ _ _ _ _ _ hJ _ S _ hae j => E3.seen_success_of hp hP hJ S hae j

end IGBlueprint.Lib.N78_Muc
