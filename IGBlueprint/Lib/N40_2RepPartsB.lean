import IGBlueprint.Lib.N40_2RepParts

/-!
# Node 40.2, repaired form: one more open part which stands alone

Only a statement. Nothing here is proved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib

/-- The pair at the start is measurable in the field, up to a null set. -/
def StartMeasPart : Prop := ∀ (K : ℝ) (p : Seed) (θ : ℝ) (n : ℕ), p.sector K → θ ∈ strictAngles →
  AEMeasurable (startS p θ n) (wpField p.r) ∧ AEMeasurable (startB p θ n) (wpField p.r)

end IGBlueprint.Lib.N40_2Rep
