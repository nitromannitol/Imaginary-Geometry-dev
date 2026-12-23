import IGBlueprint.JoiningData
import IGBlueprint.Lib.N64_5Fin
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S57Rooted
import IGBlueprint.S64Records

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.5. The contact has the native zero of 64.4. The
incident path then uses the forward perimeter, including the
complete old word following its earlier birth access. -/
theorem n64_5 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).glue := by
  exact (Lib.N64_5Fin.n64_5_of n35_3 n47_2 n57_2 n64_4) K w u hK hw hu

end IGBlueprint
