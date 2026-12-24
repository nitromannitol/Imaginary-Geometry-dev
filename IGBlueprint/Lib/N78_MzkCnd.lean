import IGBlueprint.Lib.N78_MzkFar
import IGBlueprint.Lib.N78_MztAsm
import IGBlueprint.Lib.N78_MzsLaw
import IGBlueprint.Lib.N78_MzkTop
import IGBlueprint.Lib.N78_MzrEnd

/-! # Node 78.1: `cx_cond` and the nodes after it from exactly what is open -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Myv IGBlueprint.Lib.N78_Myu IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzb IGBlueprint.Lib.N78_Mzd IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N81_2Zjn

/-- The word step on the fields with `joinedH`, from `FarStep`. -/
theorem wordH (h : N78_Mzo.FarStep) : ForPairs (WordClaimC joinedH) :=
  have hK : ∀ p e j x h, joinedH p e j x h → joined p e j x h := fun _ _ _ _ _ h => h.1
  word_ofC (headWord_mono hK (N78_Mzb.headWordStepB _)) (edgeWord_mono hK N78_Mzc.edgeWord) (N78_Mzh.edgeMean_of h)
    (N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC => OnWitC.mono hK (joined_iff.2 (a Cn hC))) N78_Mze.edgeStepJ)

/-- **`CxCond`** from the parts which are open: the value far from the corner, the law of the success, the readings, the converse and the join. -/
theorem cxCond_open (hF : N78_Mzo.FarStep) (hW : N78_Mzf.WorldEqStep) (hS : N78_Mzf.SeenStep) (hB : N78_Mzt.BackStepO) (hJ : N78_Mzs.CxJoinStepT) : N78_Mzf.CxCond :=
  N78_Mzt.cxCond_ofE (hJ hW N78_Mzs.coverStepT N78_Mxu.stopStep (E3.chordStepB_of_two N78_Myr.vanishStep N78_Myp.sameStep)) hS hB N78_Mze.edgeStepJ (N78_Myv.headJ_ofM (N78_Myv.head_weak N78_Myw.headStep))
    N78_Mze.chamberStepJ (wordH hF) (N78_Myv.landJ_ofM N78_Mza.landStepM)

/-- **81.1, 81.2, 77.0, 77.1 and 78.1** from everything of ours which is open below them. -/
theorem allNodes_open (hX : N78_Mzo.PathFarStep) (hP : N78_Mzo.PoleFarStep) (hW : N78_Mzf.WorldEqStep) (hS : N78_Mzf.SeenStep)
    (hF : N78_Mzr.FactF) (hB : N78_Mzr.FactF → N78_Mzr.JoinBackStep) (hT : N78_Mzr.TrialBackStep) (hE : N78_Mzr.EventStep) (hJ : N78_Mzs.CxJoinStepT) :
    N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 ∧ Stm78_1 :=
  have hfar := N78_Mzo.farStep_of N78_Mzv.rayFarStep hX hP
  allNodes_ofC (E3.cxMass_ofFar hfar) (cxCond_open hfar hW hS (N78_Mzr.backStepO_of3 (hB hF) hT hE) hJ)

end IGBlueprint.Lib.N78_Mzk
