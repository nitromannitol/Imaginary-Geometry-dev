import IGBlueprint.Lib.N78_MzkCnd
import IGBlueprint.Lib.N78_MzoMas
import IGBlueprint.Lib.N78_MzrFin
import IGBlueprint.Lib.N78_Mzx

/-! # Node 78.1 and the nodes after it from the four statements which are open -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N81_2Zjn

/-- **81.1, 81.2, 77.0, 77.1 and 78.1** from the law of the success, the readings, the return of the success and the join. -/
theorem allNodes_four (hW : N78_Mzf.WorldEqStep) (hS : N78_Mzf.SeenStep) (hT : N78_Mzr.TrialBackStep) (hJ : N78_Mzs.CxJoinStepT) :
    N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 ∧ Stm78_1 :=
  allNodes_ofC N78_Mzo.cxMass (cxCond_open N78_Mzo.farStep hW hS (N78_Mzr.backStepO_of2 N78_Mzx.factF hT) hJ)

end IGBlueprint.Lib.N78_Mzk
