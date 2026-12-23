import IGBlueprint.S48ConcatData
import IGBlueprint.LowConcat
import IGBlueprint.Lib.N40_4Fin
import IGBlueprint.Lib.N48_6Fin
import IGBlueprint.S42First
import IGBlueprint.Lib.N48_4Fin
import IGBlueprint.S34Cells
import IGBlueprint.S34Projection
import IGBlueprint.S48Block
import IGBlueprint.S48Closing

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 48.4. The target u is prescribed. Its centered absolute
representative need not be the section chosen on the first wall. -/
theorem n48_4 (K : ℝ) (u : ℂ) (hK : narrow K) : ordinaryCells K u := by
  exact (Lib.N48_4Fin.dev48_4_of n34_4 n34_5 n48_1 n48_3) K u hK

/-- 48.6. No restriction on the logarithmic coefficient. The
entrance identification for nonordinary parameters comes in 53.4. -/
theorem n48_6 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K) :
    occupiedLow K p ∧ lowWordClosure K p := by
  exact (Lib.N48_6Fin.n48_6_of Lib.N40_4Fin.n40_4_rep n42_2) K p hK hp

end IGBlueprint
