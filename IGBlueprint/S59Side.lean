import IGBlueprint.S59SideData
import IGBlueprint.RadialCover
import IGBlueprint.Lib.N59_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 59.1. A countable comparison list, fixed before sampling.
Equality before the next genuine landing includes that landing by
continuity. The complete tails include all threshold intervals. -/
theorem n59_1 (K : ℝ) (w : Word) (L : Set Candidate)
    (hK : 4 < K) (hw : w.branching K)
    (hc : L.Countable) (hl : ∀ d ∈ L, d.valid K w) :
    ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g →
      ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s := by
  exact Lib.N59_1Fin.n59_1 K w L hK hw hc hl

end IGBlueprint
