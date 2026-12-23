import IGBlueprint.S53DualData
import IGBlueprint.S53Readings
import IGBlueprint.S46Strip
import IGBlueprint.Lib.N53_4Fin
import IGBlueprint.Lib.N33_2_MarkedSplit
import IGBlueprint.Lib.N53_1Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N53_5Fin
import IGBlueprint.S40Gaps
import IGBlueprint.S42First
import IGBlueprint.S46Dual

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 53.4. The same regular field, including the conditional
noises on the complementary disks, is used on both sides. -/
theorem n53_4 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K) :
    occupiedLow K p ∧ inwardGraph K p (lowStrip K p) ∧
    conicalTraceLaw K p (lowStrip K p) := by
  exact (Lib.N53_4Fin.n53_4_of n34_2 (Lib.N53_1Fin.n53_1_corrected_of Lib.N33_2.MarkedSplit n34_4 n36_2) n53_3) K p hK hp

/-- 53.5. All r ≥ P/2 and all b, including the endpoint of
coincident projected rays. The two lifts remain distinguished. -/
theorem n53_5 (K : ℝ) (p : Seed) (hp : p.sector K) :
    conicalConclusion K p := by
  exact (Lib.N53_5Fin.n53_5_of n40_4 n42_2 n46_3 n53_4) K p hp

end IGBlueprint
