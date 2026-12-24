import IGBlueprint.S47HighData
import IGBlueprint.Lib.N47_4Fin
import IGBlueprint.S35Targets
import IGBlueprint.S42First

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
  exact (Lib.N47_4Fin.n47_4_of n35_3 n42_2) D K w u hK hw hu hd

end IGBlueprint
