import IGBlueprint.S53PastData
import IGBlueprint.ConeBlocks
import IGBlueprint.Lib.N53_1Fin
import IGBlueprint.Lib.N33_2_MarkedSplit
import IGBlueprint.S34Cells
import IGBlueprint.S36Jordan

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
  exact (Lib.N53_1Fin.n53_1_versioned_of Lib.N33_2.MarkedSplit n34_4 n36_2) K p z hK hp hz h0

end IGBlueprint
