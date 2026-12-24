import IGBlueprint.Lib.N78_MygEnd
import IGBlueprint.Lib.N78_Myi
import IGBlueprint.Lib.N78_MyjEnd
import IGBlueprint.Lib.N78_MueFit
import IGBlueprint.Lib.N78_MuePoc
import IGBlueprint.Lib.N78_MxsLow

/-!
# Node 78.1: `BankStep` and `EdgeStep` from the record and the cover

`shared_of`: the shared parts from the two which are still open. `bankStep`, `edgeStep`: **the tables on the bank and on the outer edge.**
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Myg

open IGBlueprint.Lib.N78_Mue

/-- The shared parts from the record and the cover. -/
theorem shared_of (hr : RecStep) (hc : CoverStep) : Shared where
  low := N78_Mxs.sideLowerStep
  clean := fun I _ X _ _ => N78_Mua.cleanBank I X.2
  record := hr
  cover := hc
  chart := chartFitStep
  pocket := pocketFitStep
  wall := N78_Myj.flowWallStep

/-- **`BankStep`**: the table on the bank. -/
theorem bankStep (hr : RecStep) (hc : CoverStep) : BankStep := bankStep_of (shared_of hr hc) N78_Myi.growStep

/-- **`EdgeStep`**: the table on the outer edge. -/
theorem edgeStep (hr : RecStep) (hc : CoverStep) : EdgeStep := edgeStep_of (shared_of hr hc) N78_Myi.growStep

end IGBlueprint.Lib.N78_Myg
