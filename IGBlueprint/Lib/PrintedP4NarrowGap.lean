import IGBlueprint.Lib.PrintedP4OneSided

/-! IG IV: the angle gap under which two flow lines from the real line are compared. -/

set_option autoImplicit false

namespace IGBlueprint.PrintedIV

/-- Lines from the points `x`, `y` of the real line with angles `θ`, `φ`: the angle of the line
from the right start minus the angle of the line from the left start is less than π.  Equal
starts carry no condition. -/
def NarrowGap (x y θ φ : ℝ) : Prop :=
  (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi)

end IGBlueprint.PrintedIV
