import IGBlueprint.S66CarriedData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 66.2. There is no upper cut at fusion for the local capacity
time. Only the entrance has to precede the global fusion. -/
theorem n66_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ C F,
      let j := Transit.mk (fusedAt K w g u) C F
      j.valid → j.globalTime 0 < j.d.time → ∀ t > 0, j.untouched t := by
  sorry

end IGBlueprint
