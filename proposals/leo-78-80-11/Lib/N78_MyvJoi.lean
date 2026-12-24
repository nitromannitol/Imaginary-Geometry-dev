import IGBlueprint.Lib.N78_MyvTxt
import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N78_MomRst

/-!
# Node 78.1, `cx_mass`: the texts with `Merged` give the texts with `Joined`

The boundary line is simple for almost every field (`N78_Mom.ae_chordX`), so `Joined` gives `Merged` (`N78_Myu.Joined.merged`): a proof of a text `…M` is a proof of the text `…J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myv
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}

/-- A property of the merged witnesses is one of the witnesses of the fields with `Joined`. -/
theorem onWitJ_ofM (hp : p.good) {R : HField → DirectedPair → Ray × Ray → Prop} (h : OnWitM p u δ e D j G x R) : N78_Myu.OnWitJ p u δ e D j G x R := by
  filter_upwards [h, N78_Mom.ae_chordX ⟨hp.1.1, hp.1.2⟩ (N78_Mpk.moving_legal hp j)] with h a b hJ x' γ hW
  exact a x' γ ⟨hW, N78_Myu.Joined.merged b.1 hJ⟩

theorem ForPairs.weakG {Q R : Claim} (hQR : ∀ p u δ e D j G x, PairParameters.good p → Q p u δ e D j G x → R p u δ e D j G x) (h : ForPairs Q) : ForPairs R :=
  fun p P hp hP u hu δ hm hf ht e D j => by
    obtain ⟨G, hG, hx⟩ := h p P hp hP u hu δ hm hf ht e D j
    exact ⟨G, hG, hx.mono fun x a b => hQR _ _ _ _ _ _ _ _ hp (a b)⟩

theorem obsJ_ofM (h : ObsStepM) : N78_Myu.ObsStepJ := ForPairs.weakG (fun _ _ _ _ _ _ _ _ hp a Cn hC => by
  obtain ⟨O, h1, h2⟩ := a Cn hC; exact ⟨O, h1, onWitJ_ofM hp h2⟩) h
theorem edgeJ_ofM (h : EdgeStepM) : N78_Myu.EdgeStepJ := ForPairs.weakG (fun _ _ _ _ _ _ _ _ hp a Cn hC => onWitJ_ofM hp (a Cn hC)) h
theorem headJ_ofM (h : HeadStepM) : N78_Myu.HeadStepJ := ForPairs.weakG (fun _ _ _ _ _ _ _ _ hp a k => by
  obtain ⟨S, h1, h2⟩ := a k; exact ⟨S, h1, onWitJ_ofM hp h2⟩) h
theorem chamberJ_ofM (h : ChamberStepM) : N78_Myu.ChamberStepJ := ForPairs.weakG (fun _ _ _ _ _ _ _ _ hp a Cn hC S hS => onWitJ_ofM hp (a Cn hC S hS)) h
theorem wordJ_ofM (h : WordStepM) : N78_Myu.WordStepJ := ForPairs.weakG (fun _ _ _ _ _ _ _ _ hp a Cn hC S hS g hg => onWitJ_ofM hp (a Cn hC S hS g hg)) h
theorem landJ_ofM (h : LandStepM) : N78_Myu.LandStepJ := ForPairs.weakG (fun _ _ _ _ _ _ _ _ hp a S hS => onWitJ_ofM hp (a S hS)) h

end IGBlueprint.Lib.N78_Myv
