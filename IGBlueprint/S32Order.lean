import IGBlueprint.S32OrderData
import IGBlueprint.Lib.N32_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 32.1. Earlier leaves attach on the left in L and on the right
in R. Both comparisons recover the same strict order. -/
theorem n32_1 {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : SeedList)
    (h : Ω → PlaneField) (L R : Ω → Tree) (ht : WholeTrees k P z h L R) :
    (∀ᵐ x ∂P, orderedCells k z (L x) (R x)) ∧
    Recovers P (fun x => geometries ⊤ z (L x)) (fun x => orderCode (leftOrder k z (L x))) ∧
    Recovers P (fun x => geometries ⊤ z (R x)) (fun x => orderCode (leftOrder k z (L x))) := by
  exact Lib.N32_1Fin.n32_1 k P z h L R ht

end IGBlueprint
