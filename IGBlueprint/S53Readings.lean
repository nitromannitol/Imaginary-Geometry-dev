import IGBlueprint.S53ReadingsData
import IGBlueprint.Lib.N53_2Fin
import IGBlueprint.Lib.N33_2_MarkedSplit
import IGBlueprint.Lib.N53_1Fin
import IGBlueprint.Lib.N53_3FinEnd
import IGBlueprint.S34Cells
import IGBlueprint.S36Jordan

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 53.2. The four parts of a turn are matched in the
prime-end coordinate, simultaneously at all the requested labels
and in every translate of the occupied band. -/
theorem n53_2 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    let d := lowVisits K p z
    ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ d.visited i → ∀ n,
      ∃ o : OuterView, o.valid (d.thinAt K h i n) := by
  exact (Lib.N53_2Fin.n53_2_corrected (Lib.N53_1Fin.n53_1_corrected_of Lib.N33_2.MarkedSplit n34_4 n36_2)) K p z hK hp hz h0

/-- 53.3. The signed height on each arc is a real number in
the recorded section. At a coincidence one interval is empty. -/
theorem n53_3 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    ∀ i, lowReadings K p z i := by
  exact (Lib.N53_3Fin.n53_3_end Lib.N33_2.MarkedSplit n34_4 n36_2) K p z hK hp hz h0

end IGBlueprint
