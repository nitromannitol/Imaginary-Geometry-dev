import IGBlueprint.S49SeparatedData
import IGBlueprint.PreSlit
import IGBlueprint.Lib.N49_1Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 49.1. In bare.circular the zero-opening, balancing and
zero-closing labels are numbered 0,1,2. The conclusion is
restricted to separated samples of a finite augmented stop. -/
theorem n49_1 (K : ℝ) (u : ℂ) (T : HField → ℝ≥0)
    (hK : narrow K) (hu : u ∈ H)
    (ht : radialStop (Word.bare.field K) (radialTarget K .bare u) 1 T) :
    remainingPlain K .bare u 1 T (plainFill K) := by
  exact (Lib.N49_1Fin.n49_1_of n34_2 n34_3 n34_4 n35_3) K u T hK hu ht

end IGBlueprint
