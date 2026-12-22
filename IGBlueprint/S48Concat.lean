import IGBlueprint.S48ConcatData
import IGBlueprint.LowConcat

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 48.4. The target u is prescribed. Its centered absolute
representative need not be the section chosen on the first wall. -/
theorem n48_4 (K : ℝ) (u : ℂ) (hK : narrow K) : ordinaryCells K u := by
  sorry

/-- 48.6. No restriction on the logarithmic coefficient. The
entrance identification for nonordinary parameters comes in 53.4. -/
theorem n48_6 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K) :
    occupiedLow K p ∧ lowWordClosure K p := by
  sorry

end IGBlueprint
