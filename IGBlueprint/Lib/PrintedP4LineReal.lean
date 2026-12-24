import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.Lib.N62_8FinDefs

/-!
# The flow line heights of a boundary line where it touches the real line

Statement only. A side chart at such a point lies on the side of the line away from the real line there. The
heights at the points of the line in the half plane are a separate lemma.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- The boundary line has flow line heights also at the interior times at which it is on the real line. -/
theorem line_banked_real (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ : ℝ)
    (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (b.line k x θ h)).pos r ∉ H →
      Banked k h (boundaryPassage k θ (b.line k x θ h)) r := by
  sorry

end IGBlueprint.PrintedIV
