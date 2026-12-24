import IGBlueprint.Lib.N78_MzjEnd
import IGBlueprint.Lib.N78_MzuEnd
import IGBlueprint.Lib.N81_2Zjp

/-! # Node 78.1 and the nodes after it, from `cx_mass` and `cx_cond` -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N81_2Zjn

/-- **81.1, 81.2, 77.0, 77.1 and 78.1** from the two statements which are open: the finite mass and the conditional law of the crossing. -/
theorem allNodes_ofC (hmass : E3.CxMass) (hcond : N78_Mzf.CxCond) :
    N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 ∧ Stm78_1 :=
  N81_2Zjp.allNodes (N78_Mzj.experimentsEndWell_of_cross (E3.crossLaw_ofC hmass hcond))

end IGBlueprint.Lib.N78_Mzk
