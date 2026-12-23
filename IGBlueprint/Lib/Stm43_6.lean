import IGBlueprint.S43KernelData
import IGBlueprint.HighCodes
import IGBlueprint.S26Reflection

/-! The statement of node 43.6 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 43.6. -/
abbrev n43_6 : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℕ → ℂ) (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : denseList hWin z),
    ∀ᵐ h ∂w.field K, ∀ s : Side,
      s.physicalRay ⊆ closure (range fun i => ((atLabel K w (z i) h).arm s).path.finish)

end IGBlueprint.Lib.Stm
