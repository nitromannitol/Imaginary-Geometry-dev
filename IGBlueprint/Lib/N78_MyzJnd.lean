import IGBlueprint.Lib.N78_MyzTop
import IGBlueprint.Lib.N78_MyuAsm

/-!
# Node 78.1, `cx_mass`: the word of the terminal chamber, for fields whose seed line joins the boundary line

`N78_MyzTop` with the condition `N78_Myu.JoinedAt`: from its first point on the boundary line on, the seed line runs along it. `wordStepJ_of`: `N78_Myu.WordStepJ` from the three
open parts and `EdgeStepJ`; `readStepJ_of`: `ReadStepJ` without `TieStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

/-- The condition of `N78_MyuTxt`. -/
def joined : Cond := N78_Myu.JoinedAt

theorem joined_iff {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}
    {R : HField → DirectedPair → Ray × Ray → Prop} : OnWitC joined p u δ e D j G x R ↔ N78_Myu.OnWitJ p u δ e D j G x R := Iff.rfl

/-- **The terminal word on fields with `Joined`.** -/
theorem wordStepJ_of (hH : HeadWordStep joined) (hW : EdgeWordStep joined) (hM : EdgeMeanStep joined) (hE : N78_Myu.EdgeStepJ) : N78_Myu.WordStepJ :=
  N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS g hg => joined_iff.1 (a Cn hC S hS g hg))
    (word_open hH hW hM (N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC => joined_iff.2 (a Cn hC)) hE))

/-- **`ReadStepJ` without `TieStep`.** -/
theorem readStepJ_of (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hC : N78_Myu.ChamberStepJ) (hL : N78_Myu.LandStepJ)
    (h₁ : HeadWordStep joined) (h₂ : EdgeWordStep joined) (h₃ : EdgeMeanStep joined) : N78_Myu.ReadStepJ :=
  N78_Myu.readStepJ_of hO hE hH hC (wordStepJ_of h₁ h₂ h₃ hE) hL

end IGBlueprint.Lib.N78_Myz
