import IGBlueprint.S64DiskData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.6. The two tests defining p and y are in the cover.
The actual gap graph includes the old or rooted field. -/
theorem n64_6 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).oneJoin := by
  sorry

/-- 64.7. The matching separating arc turns back toward the
terminal visit, unlike the retained part of the final frontier. -/
theorem n64_7 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).rootedPast := by
  sorry

end IGBlueprint
