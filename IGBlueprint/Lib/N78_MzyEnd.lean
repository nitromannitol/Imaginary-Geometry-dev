import IGBlueprint.Lib.N78_MzyTop
import IGBlueprint.Lib.N78_MzrFin
import IGBlueprint.Lib.N78_Mzx

/-!
# Node 78.1: `BackStepO`

All parts are proved: `FactF`, `JoinBackStep`, `EventStep`, `TrialBackStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mzy

/-- **`BackStepO`**, exact words, no hypotheses. -/
theorem backStepO : N78_Mzt.BackStepO := N78_Mzr.backStepO_of2 N78_Mzx.factF trialBackStep

end IGBlueprint.Lib.N78_Mzy
