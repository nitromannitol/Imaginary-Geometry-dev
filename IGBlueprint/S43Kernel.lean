import IGBlueprint.S43KernelData
import IGBlueprint.HighCodes
import IGBlueprint.S26Reflection
import IGBlueprint.Lib.N43_6Fin
import IGBlueprint.Lib.N43_5Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 43.5. Conditioning on both marked arms. Green covariance on
the whole open complement specifies independent Dirichlet noises. -/
theorem n43_5 (K : ℝ) (w : Word) (z : ℂ) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : z ∈ H) : jointArms K w z := by
  exact Lib.N43_5Fin.n43_5 K w z hK hw hz

/-- 43.6. Simultaneously on both open shores. -/
theorem n43_6 (K : ℝ) (w : Word) (z : ℕ → ℂ) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : denseList hWin z) :
    ∀ᵐ h ∂w.field K, ∀ s : Side,
      s.physicalRay ⊆ closure (range fun i => ((atLabel K w (z i) h).arm s).path.finish) := by
  exact Lib.N43_6Fin.n43_6 K w z hK hw hz

end IGBlueprint
