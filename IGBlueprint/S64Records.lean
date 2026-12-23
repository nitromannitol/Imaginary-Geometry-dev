import IGBlueprint.S64RecordsData
import IGBlueprint.Lib.N64_4Fin
import IGBlueprint.S35Targets
import IGBlueprint.S57Rooted
import IGBlueprint.S63Graphs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.4. Strict decrease at the forward encounters refers to
the lifted perimeter. The projected point can have other lifts. -/
theorem n64_4 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).footRecord := by
  exact (Lib.N64_4Fin.n64_4_of n35_3 n57_2 n63_7) K w u hK hw hu

end IGBlueprint
