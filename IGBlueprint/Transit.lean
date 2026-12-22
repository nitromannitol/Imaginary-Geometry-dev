import IGBlueprint.TransitData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.8. Every gap can be used. First and last are first
visits to the two lifted ends in global inward order. -/
theorem n64_8 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∀ s, BackwardsOn d.X (d.joined s)) ∧
      d.betweenJoins d.J ∧ d.joined.ordered d.X ∧
      ∀ C F, let j := Transit.mk d C F
             j.valid → j.growth := by
  sorry

end IGBlueprint
