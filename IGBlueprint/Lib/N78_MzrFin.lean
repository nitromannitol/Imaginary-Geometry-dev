import IGBlueprint.Lib.N78_MzrJbk
import IGBlueprint.Lib.N78_MzrEnd
import IGBlueprint.Lib.N78_MzzEnd

/-!
# Node 78.1, `BackStepO` from what is still open

`JoinBackStep` (from `FactF`) and `EventStep` are put in. What is left: `FactF` and `TrialBackStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mzr

/-- **`BackStepO` from FACT F and the trials.** -/
theorem backStepO_of2 (hF : FactF) (hT : TrialBackStep) : N78_Mzt.BackStepO := backStepO_of3 (joinBackStep hF) hT N78_Mzz.eventStep

end IGBlueprint.Lib.N78_Mzr
