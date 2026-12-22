import IGBlueprint.S34CellsData
import IGBlueprint.S32WallsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-- The future side of the recentred walls, as used by the pieces of 34.3. -/
def WideRoom (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) : Prop :=
  let V := c.openSide z .right
  c.atArea ∧ c.atMark z ∧ IsConnected (onSphere V) ∧
    (∀ a b : ℝ, c.through z ≤ a → a < b →
      ∃ t ∈ Ioo a b, c.η t ∈ points V) ∧
    (∃ l : Lens, l.atWalls k d .right ∧ l.scaled) ∧
    ∀ l : Lens, l.atWalls k d .right →
      l.window z = V ∧ StripChart (l.chartAt z) (onSphere V) (pt z) pole

end IGBlueprint.Lib.N34_3
