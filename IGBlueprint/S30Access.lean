import IGBlueprint.S30AccessData
import IGBlueprint.S29LiftsData
import IGBlueprint.S25Germ
import IGBlueprint.Lib.N30_1Proof

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- 30.1. Exceptions are counted in the prime-end chart, one
component at a time. Hidden-side contacts may occur in the collar. -/
theorem n30_1 (d : Survey n) (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray) (hf : d.samples P h γ) :
    ∀ᵐ x ∂P, ∀ (l : ℕ) (s : Schedule n l), d.cutsFit (γ x) s →
      (∀ j, ∃ t, (s j).atCut = .cut t) →
      let K := Schedule.union d.b.U d.z (γ x) s
      ∀ V, insideCompactly V d.b.U → smoothBoundary V → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (d.arc (γ x) ∘ s) V A := by
  exact (Lib.N30_1Proof.n30_1_of_n28_2 n28_2) d P h γ hf

end IGBlueprint
