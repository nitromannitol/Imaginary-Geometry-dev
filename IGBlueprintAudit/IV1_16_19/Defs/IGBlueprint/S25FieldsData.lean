import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Gauges

/-! Copies from `IGBlueprint/S25FieldsData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ballWin (z : ℂ) (R : ℝ) := win (Metric.ball z R)

variable {Ω : Type} [MeasurableSpace Ω]

end IGBlueprint

end

end
