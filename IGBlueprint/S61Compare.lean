import IGBlueprint.S61CompareData
import IGBlueprint.S59Deck

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 61.3. One comparison chosen in advance per rational time.
The eventual agreement is on the whole remaining range in the
cut coordinates, through both sides of the fusion landing. -/
theorem n61_3 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∃ G, lateComparison K w u G := by
  sorry

end IGBlueprint
