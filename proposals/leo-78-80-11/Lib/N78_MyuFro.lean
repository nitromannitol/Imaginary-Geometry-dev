import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N78_MyvTxt
import IGBlueprint.Lib.N78_MyuTxt
import IGBlueprint.Lib.N78_MpkAsm
import IGBlueprint.Lib.N78_MomRst

/-!
# Node 78.1, `cx_mass`: the parts with `Merged` give the parts with `Joined`

`Joined` (from its first point on `X` on, the seed line is a piece of `X`) gives `Merged` for almost every field, since `X` is simple. So every part `…M` (N78_MyvTxt) gives the
part `…J` (N78_MyuTxt): `EdgeStepJ.ofM`, `HeadStepJ.ofM`, `ChamberStepJ.ofM`, `WordStepTJ.ofM`, `LandStepJ.ofM`, `ObsStepJ.ofM`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myv

attribute [-instance] IGBlueprint.curveTopology

theorem ae_simple {p : PairParameters} (hp : p.good) (j : Bool) : ∀ᵐ h ∂(movingWord p j).field p.q, (lineAt p j h).Simple :=
  (N78_Mom.ae_chordX hp.1 (N78_Mpk.moving_legal hp j)).mono fun _ h => h.1

theorem onWitJ_ofM {p : PairParameters} (hp : p.good) {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}
    {R : HField → DirectedPair → Ray × Ray → Prop} (h : OnWitM p u δ e D j G x R) : OnWitJ p u δ e D j G x R := by
  filter_upwards [h, ae_simple hp j] with ω a b hJ x' γ hW
  exact a x' γ ⟨hW, Joined.merged b hJ⟩

theorem forPairs_good {Q Q' : Claim} (h : ∀ p u δ e D j G x, p.good → Q p u δ e D j G x → Q' p u δ e D j G x) (hQ : ForPairs Q) : ForPairs Q' :=
  fun p P hp hP u hu δ hm hf ht e D j => by
    obtain ⟨G, hG, ha⟩ := hQ p P hp hP u hu δ hm hf ht e D j
    exact ⟨G, hG, ha.mono fun x a hs => h p u δ e D j G x hp (a hs)⟩

theorem ObsStepJ.ofM (h : ObsStepM) : ObsStepJ :=
  forPairs_good (fun _ _ _ _ _ _ _ _ hp h Cn hC => (h Cn hC).imp fun _ h => ⟨h.1, onWitJ_ofM hp h.2⟩) h
theorem EdgeStepJ.ofM (h : EdgeStepM) : EdgeStepJ := forPairs_good (fun _ _ _ _ _ _ _ _ hp h Cn hC => onWitJ_ofM hp (h Cn hC)) h
theorem HeadStepJ.ofM (h : HeadStepM) : HeadStepJ := forPairs_good (fun _ _ _ _ _ _ _ _ hp h k => (h k).imp fun _ h => ⟨h.1, onWitJ_ofM hp h.2⟩) h
theorem ChamberStepJ.ofM (h : ChamberStepM) : ChamberStepJ := forPairs_good (fun _ _ _ _ _ _ _ _ hp h Cn hC S hS => onWitJ_ofM hp (h Cn hC S hS)) h
theorem WordStepJ.ofM (h : WordStepM) : WordStepJ := forPairs_good (fun _ _ _ _ _ _ _ _ hp h Cn hC S hS g hg => onWitJ_ofM hp (h Cn hC S hS g hg)) h
theorem WordStepTJ.ofM (h : TieStep → WordStepM) : WordStepTJ := fun hT => WordStepJ.ofM (h hT)
theorem LandStepJ.ofM (h : LandStepM) : LandStepJ := forPairs_good (fun _ _ _ _ _ _ _ _ hp h S hS => onWitJ_ofM hp (h S hS)) h

end IGBlueprint.Lib.N78_Myu
