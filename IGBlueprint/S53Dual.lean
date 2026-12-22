import IGBlueprint.S53DualData
import IGBlueprint.S46Strip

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
  sorry

/-- 53.5. All r ≥ P/2 and all b, including the endpoint of
coincident projected rays. The two lifts remain distinguished. -/
theorem n53_5 (K : ℝ) (p : Seed) (hp : p.sector K) :
    conicalConclusion K p := by
  sorry

end IGBlueprint
