import IGBlueprint.S32OrderData

/-! The statement of node 32.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 32.1. -/
abbrev n32_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : SeedList)
    (h : Ω → PlaneField) (L R : Ω → Tree) (ht : WholeTrees k P z h L R),
    (∀ᵐ x ∂P, orderedCells k z (L x) (R x)) ∧
    Recovers P (fun x => geometries ⊤ z (L x)) (fun x => orderCode (leftOrder k z (L x))) ∧
    Recovers P (fun x => geometries ⊤ z (R x)) (fun x => orderCode (leftOrder k z (L x)))

end IGBlueprint.Lib.Stm
