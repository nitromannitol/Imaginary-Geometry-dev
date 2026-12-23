import IGBlueprint.S49RootData
import IGBlueprint.Lib.N49_2Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets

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
  exact (Lib.N49_2Fin.n49_2_of n34_2 n34_3 n34_4 n35_3) K s hK

end IGBlueprint
