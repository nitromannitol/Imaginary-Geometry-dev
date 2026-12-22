import IGBlueprint.S64RecordsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.4. Strict decrease at the forward encounters refers to
the lifted perimeter. The projected point can have other lifts. -/
theorem n64_4 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).footRecord := by
  sorry

end IGBlueprint
