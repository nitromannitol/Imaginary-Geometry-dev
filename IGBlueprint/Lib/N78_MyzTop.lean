import IGBlueprint.Lib.N78_MyzAsm
import IGBlueprint.Lib.N78_MyzGro
import IGBlueprint.Lib.N78_MyzOpn
import IGBlueprint.Lib.N78_Myr
import IGBlueprint.Lib.N78_MyvAsm

/-!
# Node 78.1, `cx_mass`: the word of the terminal chamber from three open parts

`wordStepM_of`: `N78_Myv.WordStepM` (`WordStep` with the clause `Merged`) from `HeadWordStep merged`, `EdgeWordStep merged`, `EdgeMeanStep merged` and `EdgeStepM`.
`readStepM_of`: so `ReadStepM` needs no `TieStep`; `vanishStep` contains the tie at the tip. `wordStepT_of`: the old text.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

/-- The condition of `N78_MyvTxt`: the seed line merges with the boundary line. -/
def merged : Cond := fun p e j x h =>
  Merged (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) (pointAtSeed (pr x j) (e.seed (!j))) 0 h)

/-- No condition. -/
def always : Cond := fun _ _ _ _ _ => True

/-- **The terminal word**, for any condition, from the open parts. -/
theorem word_open {K : Cond} (hH : HeadWordStep K) (hW : EdgeWordStep K) (hM : EdgeMeanStep K)
    (hE : ForPairs (EdgeClaimC K)) : ForPairs (WordClaimC K) := word_of N78_Myr.vanishStep hH hW hM (opensStep K) hE growStep

theorem merged_iff {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}
    {R : HField → DirectedPair → Ray × Ray → Prop} : OnWitC merged p u δ e D j G x R ↔ N78_Myv.OnWitM p u δ e D j G x R :=
  ⟨fun h => Eventually.mono h fun _ a x' γ hW => a hW.2 x' γ hW.1, fun h => Eventually.mono h fun _ a hK x' γ hW => a x' γ ⟨hW, hK⟩⟩

/-- **With `Merged`.** -/
theorem wordStepM_of (hH : HeadWordStep merged) (hW : EdgeWordStep merged) (hM : EdgeMeanStep merged)
    (hE : N78_Myv.EdgeStepM) : N78_Myv.WordStepM :=
  N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS g hg => merged_iff.1 (a Cn hC S hS g hg))
    (word_open hH hW hM (N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC => merged_iff.2 (a Cn hC)) hE))

/-- **`ReadStepM` without `TieStep`.** -/
theorem readStepM_of (hO : N78_Myv.ObsStepM) (hE : N78_Myv.EdgeStepM) (hH : N78_Myv.HeadStepM) (hC : N78_Myv.ChamberStepM) (hL : N78_Myv.LandStepM)
    (h₁ : HeadWordStep merged) (h₂ : EdgeWordStep merged) (h₃ : EdgeMeanStep merged) : N78_Myv.ReadStepM :=
  N78_Myv.readStep_ofM hO hE hH hC (wordStepM_of h₁ h₂ h₃ hE) hL

/-- **The old text.** -/
theorem wordStepT_of (hH : HeadWordStep always) (hW : EdgeWordStep always) (hM : EdgeMeanStep always)
    (hE : EdgeStep) : WordStepT := fun _ =>
  N78_Myv.ForPairs.weak (Q := WordClaimC always) (fun _ _ _ _ _ _ _ _ a Cn hC S hS g hg => Eventually.mono (a Cn hC S hS g hg) fun _ b => b trivial)
    (word_open hH hW hM (N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC => Eventually.mono (a Cn hC) fun _ b _ => b) hE))

end IGBlueprint.Lib.N78_Myz
