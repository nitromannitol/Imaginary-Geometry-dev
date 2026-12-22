import IGBlueprint.S29ConesData
import IGBlueprint.LensFields

/-! The name of a lens at the ground copy of node 29.8, word for word as in the compiled root. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

def Tag (p : Seed) (u : ℝ) (a : Ray) (i : ℕ) (l : Lens) : Prop :=
  l.based p u a ∧ l.scaled ∧ sInf {j | planeList j ∈ l.physical} = i

end IGBlueprint.Lib.N29_8
