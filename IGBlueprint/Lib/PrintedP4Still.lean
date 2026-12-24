import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.RayFamilies
import IGBlueprint.Traversals
import IGBlueprint.QuotientField
import IGBlueprint.Lib.N62_8FinDefs

/-!
# A boundary line which starts at the continuation threshold

Such a line does not move.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin

/-- A word which starts at the continuation threshold gives no time in the half-plane. -/
theorem line_threshold_still (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ : ℝ)
    (hw : ¬ (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (b.line k x θ h)).pos r ∉ H := by sorry

end IGBlueprint.PrintedIV
