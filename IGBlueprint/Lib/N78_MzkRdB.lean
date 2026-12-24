import IGBlueprint.Lib.N78_MzgTop
import IGBlueprint.Lib.N78_Mze
import IGBlueprint.Lib.N78_MyuObs
import IGBlueprint.Lib.N78_MywTop
import IGBlueprint.Lib.N78_MzaTop
import IGBlueprint.Lib.N78_MyvJoi

/-! # Node 78.1, `cx_mass`: the reading step from what is open of the terminal word -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzk
open IGBlueprint IGBlueprint.Lib

/-- **`ReadStepC joinedH`** from the head word, the edge word and the walk along the edge. -/
theorem readStep_openB (h₁ : N78_Mzb.HeadWordStepB N78_Myz.joined) (h₂ : N78_Mzd.EdgeWordStepC N78_Myz.joined) (h₄ : N78_Mzg.WalkStepB) :
    N78_Mzd.ReadStepC N78_Mzd.joinedH :=
  N78_Mzg.readStepH_cutB N78_Myu.obsStepJ N78_Mze.edgeStepJ (N78_Myv.headJ_ofM (N78_Myv.head_weak N78_Myw.headStep)) N78_Mze.chamberStepJ
    (N78_Myv.landJ_ofM N78_Mza.landStepM) h₁ h₂ N78_Mzg.lineStepB h₄

end IGBlueprint.Lib.N78_Mzk
