import IGBlueprint.S52DimensionData
import IGBlueprint.S38CircleData
import IGBlueprint.SectorGaps

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def sourceMax (k r : ℝ) := ⌈2*lp k / r⌉₊

def mixedContact (p : Seed) (d : Walls) :=
  let b := wallLines p d
  let M := sourceMax p.q p.r
  (range b.2.pos ∩ deck M '' range b.1.pos).Nonempty

end IGBlueprint
