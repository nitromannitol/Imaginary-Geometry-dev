import IGBlueprint.S03
import IGBlueprint.Derivatives
import IGBlueprint.Lib.N17_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 17.3. The two lower bounds are simultaneous and inclusive.
The marks remain adjacent to the new opening. -/
theorem n17_3 (K a b : ℝ) (hK : narrow K) (ha : crit K ≤ a) (hb : crit K ≤ b) :
    AdjacentReversal K a b ∧ AdjacentReversal K 0 0 ∧
      reverseLaw (chordal K .bare) = chordal K .bare := by
  exact Lib.N17_3Fin.n17_3 K a b hK ha hb

end IGBlueprint
