import IGBlueprint.Lib.N78_MylFlo
import IGBlueprint.Lib.N78_MylFou
import IGBlueprint.Lib.N78_MylHld

/-!
# Node 78.1, root of `cross_exists`, with `TwinStep` as a hypothesis

`TwinStep` is proved (`N78_MwdTop`), but that module loads much more; it is put in in `N78_MylEnd`, where the list of the open statements stands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **`cross_exists`** in the words of the other group, from exactly the open statements. -/
theorem cross_exists_of_twin (htwin : N78_Muf.TwinStep) (hmass : CxMass) (hsame : CxSame)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ) :
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
            IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧ AEMeasurable κ ρ0 ∧
            (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
              (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
                ∫⁻ w in A, κ w (B ∩ {B : Curve | B.finish ∈ w.1.receive (!j)}) ∂ρ0) ∧
            ∀ᵐ w ∂ρ0, CutHeld p j w ∧ FlowPart w.1 p w.2 (!j) (κ w) :=
  cross_exists_of_four (cxFlow_of htwin) hmass cxHeld hsame p P hp hP u hu δ hm hf ht

end IGBlueprint.E3
