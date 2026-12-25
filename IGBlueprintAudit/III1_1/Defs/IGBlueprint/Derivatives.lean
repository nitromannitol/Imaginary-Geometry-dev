import IGBlueprintAudit.III1_1.Defs.IGBlueprint.Chordal

/-! Copies from `IGBlueprint/Derivatives.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def changeEnds (c : Curve) := c.rev.map exchange
def reverseLaw (μ : Measure Curve) := μ.map changeEnds

end IGBlueprint

end

end
