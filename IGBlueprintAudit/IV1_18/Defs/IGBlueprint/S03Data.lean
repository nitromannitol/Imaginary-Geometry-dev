import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Chordal

/-! Copies from `IGBlueprint/S03Data.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def backwards (μ : Measure Curve) := μ.map Curve.rev

end IGBlueprint

end

end
