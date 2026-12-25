import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CounterBands
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Bands
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Walk

/-! Copies from `IGBlueprint/Arms.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Chamber.image (C : Chamber) (f : SphereMap) : Chamber :=
  ⟨f '' C.U,f C.enter,f C.leave⟩

end IGBlueprint

end

end
