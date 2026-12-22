import IGBlueprint.S49SeparatedData
import IGBlueprint.PreSlit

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
  sorry

end IGBlueprint
