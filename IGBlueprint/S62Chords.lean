import IGBlueprint.S62ChordsData
import IGBlueprint.LandingCharts
import IGBlueprint.Lib.N62_5Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 62.5. All layers are functions of a single unzipped field.
Only the middle range of cumulatives requires the chord graphs. -/
theorem n62_5 (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) :
    returnLaw K w u θ := by
  exact Lib.N62_5Fin.n62_5 K w u θ hK hw hu ht

end IGBlueprint
