import IGBlueprint.Lib.N78_MzkFou
import IGBlueprint.Lib.N78_MzpTop
import IGBlueprint.Lib.N78_Mzq

/-! # Node 78.1 and the nodes after it from the two statements which are open -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N81_2Zjn

/-- **81.1, 81.2, 77.0, 77.1 and 78.1** from the return of the success and the join of the law. -/
theorem allNodes_two (hT : N78_Mzr.TrialBackStep) (hJ : N78_Mzs.CxJoinStepT) :
    N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 ∧ Stm78_1 :=
  allNodes_four N78_Mzp.worldEqStep N78_Mzq.seenStep hT hJ

end IGBlueprint.Lib.N78_Mzk
