import IGBlueprint.S48ClosingData
import IGBlueprint.HydroCuts
import IGBlueprint.Lib.N48_2Fin
import IGBlueprint.Lib.N48_3Fin
import IGBlueprint.S34Cells
import IGBlueprint.S36Jordan

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 48.2. A single dense list works for every cut. On the
event being tested there is still a closing access. -/
theorem n48_2 (K : ℝ) (hK : narrow K) : ∃ z, lowerLabels K z := by
  exact (Lib.N48_2Fin.dev48_2_of n34_4 n36_2) K hK

/-- 48.3. Off-target completions are required at all times.
Identification with an entire upper cell is at the marked cuts. -/
theorem n48_3 (K : ℝ) (hK : narrow K) : lowerClosing K := by
  exact (Lib.N48_3Fin.dev48_3_of n34_4 n36_2) K hK

end IGBlueprint
