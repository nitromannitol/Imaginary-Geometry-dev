import IGBlueprint.S34ProjectionData
import IGBlueprint.Lib.N34_5FinTop
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

/-- 34.5. One full-probability event for the countable lists.
Every flat is collapsed with both endpoints retained. -/
theorem n34_5 (k : ℝ) (P : Measure Ω) (z u : ℕ → ℂ) (h : Ω → PlaneField)
    (L R : ℕ → Ω → Ray) (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ∀ i, ordinarySample P (.plane (period k)) k (z i) (π/2) h (L i))
    (hr : ∀ i, ordinarySample P (.plane (period k)) k (z i) (-π/2) h (R i)) :
    (∀ᵐ x ∂P, ∀ i, (ordinaryContour k (h x)).atMark (z i)) ∧
    ∀ j, ordinaryProjection P k (u j) h z L R := by
  exact (Lib.N34_5Fin.n34_5_top n34_2 n34_3 n34_4) k P z u h L R hk hp hl hr

end IGBlueprint
