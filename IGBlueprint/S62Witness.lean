import IGBlueprint.S62WitnessData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 62.6. In the first clause s can have either sign and
the remote intervals of the held incoming stage can be illegal.
The second specializes to the successive copies, including the
last joint with zero shift in the original field. -/
theorem n62_6 (K : ℝ) (hK : narrow K) :
    continuationRule (dual K) ∧
    ∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ θ ∈ Icc (π/2) (3*π/2),
      ∀ᵐ g ∂w.field K, let a := outwardArrival K w u θ g
                     a.regularHit → a.throughCopies := by
  sorry

end IGBlueprint
