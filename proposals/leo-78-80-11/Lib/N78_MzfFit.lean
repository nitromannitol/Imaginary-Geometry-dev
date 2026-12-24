import IGBlueprint.Lib.N78_MzfTxt
import IGBlueprint.Lib.N78_MzdTxt

/-!
# Node 78.1, `cx_cond`: the cut fits the condition `joinedH`

`both` of `N78_MzfTxt` IS the condition `N78_Mzd.joinedH`. `ReadJoinStepH` replaces `ReadJoinStep`: the word step is taken for `joinedH`, since on the
fields with `Joined` alone it cannot be had. `cxCond_ofH`: `cx_cond` from the open parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

/-- The condition of this cut is the condition. -/
theorem both_eq : both = N78_Mzd.joinedH := rfl

theorem both_joined {p : PairParameters} {e : Exp} {j : Bool} {x : DirectedPair} {h : HField} (hb : both p e j x h) : N78_Myu.JoinedAt p e j x h := hb.1

/-- **Open** (assembly, geometry). `ReadEqStep` from `SeenStep`, `BackStep`, the five parts of `ReadStepJ` which hold on `Joined`, and the word step for `joinedH`. -/
def ReadJoinStepH : Prop := SeenStep → BackStep → N78_Myu.ObsStepJ → N78_Myu.EdgeStepJ → N78_Myu.HeadStepJ → N78_Myu.ChamberStepJ →
  ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH) → N78_Myu.LandStepJ → ReadEqStep

/-- The end: `cx_cond` from the open parts. -/
theorem cxCond_ofH (hJ : CxJoinStep) (hR : ReadJoinStepH) (hW : WorldEqStep) (hC : CoverStep) (hS : SeenStep) (hB : BackStep)
    (hSt : StopStep) (hCh : N78_Mxw.ChordStepB) (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hCm : N78_Myu.ChamberStepJ)
    (hWd : ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH)) (hL : N78_Myu.LandStepJ) : CxCond :=
  hJ hW hC hSt hCh (hR hS hB hO hE hH hCm hWd hL)

end IGBlueprint.Lib.N78_Mzf
