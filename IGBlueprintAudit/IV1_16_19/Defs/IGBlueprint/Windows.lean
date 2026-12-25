import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings

/-! Copies from `IGBlueprint/Windows.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Greenian (U : Window) : Prop :=
  (points U).Nonempty ∧ LQGMetric.ZBAdmissible U

end IGBlueprint

end

end
