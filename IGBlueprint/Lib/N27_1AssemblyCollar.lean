import IGBlueprint.Lib.N27_1Assembly
import IGBlueprint.Lib.N27_1CollarLaw

/-! Node 27.1 (board draft, igc-c2): the frozen statement from Part A (small symmetric wall trials)
and Part B in the form of `CollarLaw` (better/27.1 steps 3–5; step 6 is proved in
`N27_1RefGen`/`N27_1RefLaw`/`N27_1CollarLaw`). Intermediate only, not a root premise. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem n27_1_of_collarLaw {k : ℝ}
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hB : CollarLaw.CollarLaw k) : Goal k :=
  n27_1_of_parts hA (CollarLaw.shrinkingTrials_of_collarLaw hB)

end IGBlueprint.Lib.N27_1
