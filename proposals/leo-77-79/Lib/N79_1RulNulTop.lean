import IGBlueprint.Lib.N79_1RulNulEnd
import IGBlueprint.Lib.N79_1RulBasCov
import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1RulMrk

/-!
# `NullStep` (step 1b of node 79.1) from `CopyMeetStep`

The held line does not cross its next copy (`CopyStep`): the contacts on the inner edge and the marks are proved (`copyBaseStep_of`, `coverHalf`,
`markStep`), the contacts in the open strip are the hypothesis `CopyMeetStep`. The text `CalStep` is not used: the companion file reports that it is false as typed.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1RulNul

open IGBlueprint.Lib

/-- The held line does not cross its next copy, from the contacts in the open strip. -/
theorem copyStep_of_meet (hMeet : N79_1RulHld.CopyMeetStep) : N79_1RulHld.CopyStep :=
  N79_1RulHld.copyStep_of hMeet (N79_1RulBas.copyBaseStep_of N79_1Cov.coverHalf) N79_1RulMrk.markStep

/-- **`NullStep` from `CopyMeetStep`.** -/
theorem nullStep_of_meet (hMeet : N79_1RulHld.CopyMeetStep) : N79_1Rul.Rai.NullStep := nullStep_of (copyStep_of_meet hMeet)

end IGBlueprint.Lib.N79_1RulNul
