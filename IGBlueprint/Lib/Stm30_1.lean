import IGBlueprint.S30AccessData
import IGBlueprint.S29LiftsData
import IGBlueprint.S25Germ

/-! The statement of node 30.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 30.1. -/
abbrev n30_1 : Prop :=
  ∀ {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray) (hf : d.samples P h γ),
    ∀ᵐ x ∂P, ∀ (l : ℕ) (s : Schedule n l), d.cutsFit (γ x) s →
      (∀ j, ∃ t, (s j).atCut = .cut t) →
      let K := Schedule.union d.b.U d.z (γ x) s
      ∀ V, insideCompactly V d.b.U → smoothBoundary V → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (d.arc (γ x) ∘ s) V A

end IGBlueprint.Lib.Stm
