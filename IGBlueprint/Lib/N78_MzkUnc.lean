import IGBlueprint.Lib.N78_MzkOne
import IGBlueprint.Lib.N78_CxJoinT

/-! # Nodes 81.1, 81.2, 77.0, 77.1 and 78.1, without hypotheses -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N81_2Zjn

/-- `cx_cond`: the conditional law of the rest of the moving crossing. -/
theorem cxCond : N78_Mzf.CxCond := cxCond_ofJoin N78_CxJ.cxJoinStepT

/-- **81.1, 81.2, 77.0, 77.1 and 78.1.** -/
theorem allNodes : N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 ∧ Stm78_1 :=
  allNodes_ofJoin N78_CxJ.cxJoinStepT

end IGBlueprint.Lib.N78_Mzk
