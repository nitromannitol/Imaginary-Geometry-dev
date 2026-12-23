import IGBlueprint.OccupiedStrip

/-! Node 46.1: the order in which two arms reach infinity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The height at which the arm leaves the line `re = M` for the last time. -/
def lastHeight (a : OffRay) (M : ℝ) : ℝ := (a.u (sSup {t | 0 ≤ t ∧ (a.u t).re = M})).im

/-- The arm `b` reaches infinity above the arm `a`. -/
def ArmsUp (a b : OffRay) : Prop := ∀ᶠ M in atTop, lastHeight a M < lastHeight b M

end IGBlueprint.Lib.N46_1
