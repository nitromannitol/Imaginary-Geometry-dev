import IGBlueprint.S62OldData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 62.7. Normalize to the eastern launch. The first clause
about the old banks does not require a chord construction. -/
theorem n62_7 (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) :
    ∀ᵐ g ∂w.field K,
      let a := outwardArrival K w u θ g
      a.regularHit → a.oldCollars ∧ a.oldLifts ∧
        (w.returnRange K → ∀ j ≤ a.turns, a.oldFacing j) := by
  sorry

end IGBlueprint
