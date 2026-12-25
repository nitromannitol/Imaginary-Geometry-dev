import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Walk

/-! Copies from `IGBlueprint/Bands.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def logPoint (z : ℂ) : Sph := pt (Complex.exp z)

end IGBlueprint

end

end
