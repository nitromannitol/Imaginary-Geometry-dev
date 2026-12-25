import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.ContourCells

/-! Copies from `IGBlueprint/S34CellsData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {Ω : Type} [MeasurableSpace Ω]

def wallData (L R : Ω → Ray) (x : Ω) := ((L x).ground,(L x).companion (R x))

def ordinaryContour (k : ℝ) (h : PlaneField) := planeContour k (reduceField (period k) h)

end IGBlueprint

end

end
