import IGBlueprint.Lib.N30_4FinRel
import IGBlueprint.Lib.N30_3FinDefs

/-!
# Node 30.4, `OneMoreJoin`: the stages before a join, as a statement

`StagesExist`: cuts of the ray of one request, which stay off the other components, give stages
(`Advances`) before a join. Their records are read from the records of the cuts, and their plates are explicit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N30_4FinJoi
open IGBlueprint IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_4Fin

/-- Stages before a join, from cuts of the ray of the request `u`. -/
def StagesExist : Prop :=
  ∀ {n m : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω) (u : Fin m)
    (A : ℕ → Ω → RayCut), Geo P r → (∀ᵐ x ∂P, r.active x u) →
    (∀ q, Geo P (snocRun r (fun x => (r.s x u).label) (A q))) →
    (∀ᵐ x ∂P, ∀ q, A q x ≠ .seed → ∀ i, r.active x i → ¬ r.sameComponent x i u →
      Disjoint ((A q x).pointsSeen d.b.U (r.anchor x u) (r.γ x (r.s x u).label)) (r.pieces x i)) →
    ∃ g : Advances r, g.beforeJoin P ∧
      Recovers P (fun x q => (snocRun r (fun x => (r.s x u).label) (A q)).Z x) g.records ∧
      ∀ᵐ x ∂P, ∀ i, r.active x i → ∀ y, y ∈ ⋃ t, g.plates x t i ↔
        (∃ i', (r.s x i').label = (r.s x i).label ∧ y ∈ r.pieces x i') ∨
        ((r.s x i).label = (r.s x u).label ∧ ∃ q, A q x ≠ .seed ∧
          y ∈ (A q x).pointsSeen d.b.U (r.anchor x u) (r.γ x (r.s x u).label))

end IGBlueprint.Lib.N30_4FinJoi
