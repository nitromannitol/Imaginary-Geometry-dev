import IGBlueprint.S53PastData
import IGBlueprint.ConeBlocks

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 53.1. Read the whole marked past in accumulated spherical
area with the exterior field and relative integer labels. The
orthogonal remainder is retained in each compact projection test. -/
theorem n53_1 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    filledCone K p z := by
  sorry

end IGBlueprint
