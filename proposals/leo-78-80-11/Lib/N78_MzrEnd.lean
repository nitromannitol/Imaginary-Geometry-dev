import IGBlueprint.Lib.N78_MzrAsm
import IGBlueprint.Lib.N78_MyuObs

/-!
# Node 78.1, `BackStep`: the end

**`backStepO_of3`**: `BackStepO` from its three open parts; `ObsStepJ` is proved (`N78_Myu.obsStepJ`) and put in.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mzr

/-- **`BackStepO` from the three parts.** -/
theorem backStepO_of3 (hJ : JoinBackStep) (hT : TrialBackStep) (hE : EventStep) : N78_Mzt.BackStepO :=
  backStepO_of hJ hT hE N78_Myu.obsStepJ

/-- The same with the junction taken from FACT F. -/
theorem backStepO_ofF (hF : FactF) (hJ : FactF → JoinBackStep) (hT : TrialBackStep) (hE : EventStep) : N78_Mzt.BackStepO :=
  backStepO_of3 (hJ hF) hT hE

end IGBlueprint.Lib.N78_Mzr
