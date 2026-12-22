import IGBlueprint.ContourCells

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {Ω : Type} [MeasurableSpace Ω]

def wallData (L R : Ω → Ray) (x : Ω) := ((L x).ground,(L x).companion (R x))
def wallSection (k : ℝ) (L : Ω → Ray) (h : Ω → PlaneField) (x : Ω) :=
  (L x).groundField (.flow k 0 0) (h x)
def ordinaryContour (k : ℝ) (h : PlaneField) := planeContour k (reduceField (period k) h)

end IGBlueprint
