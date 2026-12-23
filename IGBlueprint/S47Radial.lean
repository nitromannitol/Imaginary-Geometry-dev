import IGBlueprint.S47RadialData
import IGBlueprint.Candidates
import IGBlueprint.S35Targets
import IGBlueprint.S42First
import IGBlueprint.Lib.N47_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 47.2. The comparison family is fixed before sampling. E can
include words not subsequently chosen as radial comparisons. -/
theorem n47_2 (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (E : Set Candidate)
    (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) (hz : denseList hWin z)
    (hc : E.Countable) (he : ∀ d ∈ E, d.valid K w) :
    (∀ᵐ g ∂w.field K, preFusion K w u z g) ∧
    ∃ B, comparisons K w u B ∧ beforeSelection K w u z (E ∪ B) := by
  exact (Lib.N47_2Fin.n47_2_of n35_3 n42_2) K w u z E hK hw hu hz hc he

end IGBlueprint
