import IGBlueprint.S49RootData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 49.2. Boundary targets in a general continuous extension
are named before projection. Finiteness of area is physical. -/
theorem n49_2 (K : ℝ) (s : Side) (hK : narrow K) :
    (Side.left.rootHeight K = Side.right.rootHeight K ↔ K = 6) ∧
    rooted K s (rootFill K s) ∧
    ∀ U f, Bornology.IsBounded (points U) → Extended f half (onSphere U) →
      rootedPhysical K s U f := by
  sorry

end IGBlueprint
