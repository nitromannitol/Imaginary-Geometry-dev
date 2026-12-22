import IGBlueprint.S66ProperData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 66.3. Use the marked cover from the original opening.
The conditional product includes the actual component fields. -/
theorem n66_3 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    lowerProper K w u := by
  sorry

end IGBlueprint
