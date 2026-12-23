import IGBlueprint.Lib.N79_1RulWalTop
import IGBlueprint.Lib.N79_1RulMrkSec

/-!
# `WallStep` (step 1b of 79.1) from the contacts of a held line with its copy

`MarkStep` and `SkipSecondStep` are proved in `N79_1RulMrk` and `N79_1RulMrkSec`. Two statements at single contacts are left.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1RulWal

open N79_1RulHld

theorem wallStep_of_contacts (hMeet : CopyMeetStep) (hBase : CopyBaseStep) : N79_1Rul.WallStep :=
  wallStep_of_parts hMeet hBase N79_1RulMrk.markStep N79_1RulMrk.skipSecondStep

end IGBlueprint.Lib.N79_1RulWal
