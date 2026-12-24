import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.RayFamilies
import IGBlueprint.Traversals
import IGBlueprint.QuotientField
import IGBlueprint.Lib.N62_8FinDefs

/-!
# The flow line heights of a boundary line at all times off the real line

Also after the line has touched the real line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin

/-- The boundary line has flow line heights at every interior time at which it is in the
half-plane. -/
theorem line_banked_everywhere (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ : ℝ)
    (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (b.line k x θ h)).pos r ∈ H →
      Banked k h (boundaryPassage k θ (b.line k x θ h)) r := by sorry

end IGBlueprint.PrintedIV
