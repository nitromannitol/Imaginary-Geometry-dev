import IGBlueprint.S47HighData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 47.4. The chart is fixed by the original opening and the
prescribed interior point. All component assertions use the
actual restriction of this one field and the actual traversal. -/
theorem n47_4 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : D.forProfile w u) :
    upperProper D K w u := by
  sorry

end IGBlueprint
