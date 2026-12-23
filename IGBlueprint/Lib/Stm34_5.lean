import IGBlueprint.S34ProjectionData

/-! The statement of node 34.5 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 34.5. -/
abbrev n34_5 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z u : ℕ → ℂ) (h : Ω → PlaneField)
    (L R : ℕ → Ω → Ray) (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ∀ i, ordinarySample P (.plane (period k)) k (z i) (π/2) h (L i))
    (hr : ∀ i, ordinarySample P (.plane (period k)) k (z i) (-π/2) h (R i)),
    (∀ᵐ x ∂P, ∀ i, (ordinaryContour k (h x)).atMark (z i)) ∧
    ∀ j, ordinaryProjection P k (u j) h z L R

end IGBlueprint.Lib.Stm
