import IGBlueprint.S48ClosingData
import IGBlueprint.HydroCuts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 48.2. A single dense list works for every cut. On the
event being tested there is still a closing access. -/
theorem n48_2 (K : ℝ) (hK : narrow K) : ∃ z, lowerLabels K z := by
  sorry

/-- 48.3. Off-target completions are required at all times.
Identification with an entire upper cell is at the marked cuts. -/
theorem n48_3 (K : ℝ) (hK : narrow K) : lowerClosing K := by
  sorry

end IGBlueprint
