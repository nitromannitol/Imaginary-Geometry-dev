import IGBlueprint.Lib.N78_MzkTwo
import IGBlueprint.Lib.N78_MzyEnd

/-! # Node 78.1 and the nodes after it from the join of the conditional law alone -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N81_2Zjn

/-- The step of the readings, without hypotheses. -/
theorem readEqStep : N78_Mzf.ReadEqStep :=
  N78_Mzt.readJoinO N78_Mzq.seenStep N78_Mzy.backStepO N78_Mze.edgeStepJ (N78_Myv.headJ_ofM (N78_Myv.head_weak N78_Myw.headStep)) N78_Mze.chamberStepJ
    (wordH N78_Mzo.farStep) (N78_Myv.landJ_ofM N78_Mza.landStepM)

/-- **All premises of the join are proved**: `CxCond` from `CxJoinStepT`. -/
theorem cxCond_ofJoin (hJ : N78_Mzs.CxJoinStepT) : N78_Mzf.CxCond :=
  hJ N78_Mzp.worldEqStep N78_Mzs.coverStepT N78_Mxu.stopStep (E3.chordStepB_of_two N78_Myr.vanishStep N78_Myp.sameStep) readEqStep

/-- **81.1, 81.2, 77.0, 77.1 and 78.1** from the join. -/
theorem allNodes_ofJoin (hJ : N78_Mzs.CxJoinStepT) :
    N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 ∧ Stm78_1 :=
  allNodes_ofC N78_Mzo.cxMass (cxCond_ofJoin hJ)

end IGBlueprint.Lib.N78_Mzk
