import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RegularStarts
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Geometry

/-! Copies from `IGBlueprint/S47Hits.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

structure HitBook where
  boundary : ℕ → ℂ
  marks : Finset ℂ

abbrev HitName := (ℚ × ℚ × ℚ) ⊕ ℕ

namespace HitBook

def valid (d : HitBook) :=
  range d.boundary ⊆ circle \ (d.marks : Set ℂ) ∧ circle ⊆ closure (range d.boundary)

def tests (d : HitBook) : HitName → Set ℂ
  | .inl q =>
    let x := (q.1 : ℂ) + (q.2.1 : ℂ)*Complex.I
    if 0 < q.2.2 ∧ ‖x‖ + q.2.2 < 1 then Metric.closedBall x q.2.2 else ∅
  | .inr j => {d.boundary j}

end HitBook

end IGBlueprint

end

end
