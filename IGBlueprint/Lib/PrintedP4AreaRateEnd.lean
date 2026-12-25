import IGBlueprint.PrintedR4AJointLawStmt
import IGBlueprint.Lib.PrintedR4AGlue
import IGBlueprint.Lib.PrintedP4AreaDrive

/-!
The rate for the area of the hull of the line from the real point, from the equation of its driving function.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace

namespace IGBlueprint.PrintedIV
open IGBlueprint.PrintedIV.Domain
open scoped Classical NNReal ENNReal Real

open IGBlueprint.PrintedIV.R4A in
/-- The rate for the area of the hull of the line from the real point. -/
theorem area_rate : ∀ (k α β x θ : ℝ) (z : ℂ) (b : Steps), flowing k → -chi k < α →
    0 < z.im → b.valid → AreaRate k α β x θ z b := by
  intro k α β x θ z b hk _ hz hb Ω _ P _ h η ζ W VL VR hm hlaw hd
  have heq := singular_drive_equation_holds k α β x θ z hk hz b hb P h η ζ W VL VR hm hlaw hd
  unfold SingularDrive at hd
  dsimp only at hd
  obtain ⟨h', -, -, hpath, hX, -⟩ := hd
  exact IGBlueprint.PrintedIV.AreaRate.area_rate_of_drive_equation k α β x θ z hk.1 hk.2 hz b P η ζ W VL VR hX hpath heq

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.area_rate
