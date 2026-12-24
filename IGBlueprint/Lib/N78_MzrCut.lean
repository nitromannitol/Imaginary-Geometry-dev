import IGBlueprint.Lib.N78_MzrTxt
import IGBlueprint.Lib.N78_MztTxt

/-!
# Node 78.1, `BackStep`: the cut

The set `R` of records is not described by clauses. Two fields with the same record are compared: `h₁` is the field of a witness, `h₂` has the same record (in countably many
readings `φ`), it is alive, and its rest arrives in the receiver of the observation of the witness. `R` is the set of the records whose fibre holds a witness with positive mass.

* `JoinBackStep` (flow lines, plane; from `FactF`): then `h₂` has `both` and `Sides`.
* `TrialBackStep` (plane; no flow lines): then every trial of `G` with the curves of `h₂` and gap zero succeeds, with the level and the stop of the witness.
* `EventStep` (measure): inside every conull set of trials there is one for which the fields of the witnesses are a null measurable set.

`N78_MzrAsm.backStepO_of` gives `BackStepO` from these three and `ObsStepJ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- `(x', γ)` is a witness of `h` in `G` whose cut has the level `k₀` and whose stub ends at the stop `S`. -/
def WitAt (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair) (S : Stop) (k₀ : ℕ)
    (h : HField) (x' : DirectedPair) (γ : Ray × Ray) : Prop :=
  Witness p e δ u D j G x h x' γ ∧ cutLevel u D (obs e δ x' γ) = k₀ ∧ TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h)

/-- The boundary line of `h` is alive at the stop `S` for the edge of the observation `o`, and its rest arrives in the receiver of the moving path. -/
def Comes2 (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (S : Stop) (o : OuterObservation) (h : HField) : Prop :=
  S.alive (edgeOf (lensM e j x) o) (lineAt p j h) ∧
    Arrives o (lensM e j x) (!j) ((S.rest (lineAt p j h)).through (edgeOf (lensM e j x) o))

/-- For two fields with the same record, of which the first has the witness `(x₁, γ₁)` and the second arrives where the witness does, `Q h₂ x₁ γ₁` holds. -/
def Compare (Q : ℕ → Stop → HField → Prop) : Claim := fun p u δ e D j G x =>
  ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn → ∀ S : Stop, S.good → ∀ k₀ : ℕ,
    ∃ (φ : Three × Curve → ℕ → Bool) (N : Set HField), Measurable φ ∧ (∀ᵐ h ∂(movingWord p j).field p.q, h ∈ N) ∧
      ∀ h₁ ∈ N, ∀ h₂ ∈ N, φ (recAt p e j x Cn S h₁) = φ (recAt p e j x Cn S h₂) → both p e j x h₁ → ∀ x₁ γ₁, WitAt p u δ e D j G x S k₀ h₁ x₁ γ₁ →
        Comes2 p e j x S (obs e δ x₁ γ₁) h₂ → Q k₀ S h₂

/-- The junction: the second field has `both` and `Sides`. -/
def JoinBackClaim : Claim := fun p u δ e D j G x => Compare (fun _ _ h => both p e j x h ∧ Sides p e j x h) p u δ e D j G x

/-- **Open** (flow lines, plane; from `FactF`). The junction comes back. -/
def JoinBackStep : Prop := ForPairs JoinBackClaim

/-- The trials: those of `G` with the curves of the second field and with gap zero succeed, with the same level and stop. The junction is given. -/
def TrialBackClaim : Claim := fun p u δ e D j G x => Compare (fun k₀ S h => both p e j x h → Sides p e j x h → ∀ x' γ, (x', γ) ∈ G → Fits p e j x h x' γ → GapZero e x' γ →
  Succeeds e δ u D x' γ ∧ cutLevel u D (obs e δ x' γ) = k₀ ∧ TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h)) p u δ e D j G x

/-- **Open** (plane, no flow lines). The success comes back. -/
def TrialBackStep : Prop := ForPairs TrialBackClaim

/-- **Open** (measure). Inside every conull set of trials there is one for which, for almost every pair, the fields with `both` and a witness of given level and stop are a null
measurable set. (Not every set of trials has this property: a set `G` of trials need not be measurable.) -/
def EventStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool) (G₀ : Set (DirectedPair × (Ray × Ray))), Conull p P e G₀ →
    ∃ G ⊆ G₀, Conull p P e G ∧ ∀ᵐ x ∂P, SameLens e j (pr x j) → ∀ S : Stop, S.good → ∀ k₀ : ℕ,
      NullMeasurableSet {h | both p e j x h ∧ ∃ x' γ, WitAt p u δ e D j G x S k₀ h x' γ} ((movingWord p j).field p.q)

end IGBlueprint.Lib.N78_Mzr
