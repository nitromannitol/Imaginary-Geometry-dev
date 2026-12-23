import IGBlueprint.S46DualData
import IGBlueprint.OccupiedStrip
import IGBlueprint.S45Driver
import IGBlueprint.Lib.N46_3FinRdXEnd
import IGBlueprint.Lib.N33_2_MarkedSplit
import IGBlueprint.S34Inward
import IGBlueprint.S42Occupied
import IGBlueprint.S44Order
import IGBlueprint.S46Strip

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 46.3. The projected strip is the field graph, including the
whole signed entrance law and not just its marginal trajectory.
At r = P/2 the two packed banks are still distinct. -/
theorem n46_3 (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    inwardGraph K p (highStrip K p) ∧
    ∀ D : PlaneDictionary, D.dense p rationalAngles →
      ∀ᵐ x ∂wpField p.r,
        let a := highStrip K p x.rep
        let d := sectorWalls p x.rep
        let L := lowLine p x.rep
        let R := highLine p x.rep
        a.trace = packedSector p d ∧
        frontier a.trace = L.packedLine.trace ∪ R.packedLine.trace ∧
        a.trace = strictRanges D p x.rep ∧
        (a.map expPacked).trace = strictPhysical D p x.rep := by
  exact (Lib.N46_3Fin.n46_3_of_nodes n34_2 n42_4 n44_3 Lib.N33_2.MarkedSplit n46_1) K p hK hp

end IGBlueprint
