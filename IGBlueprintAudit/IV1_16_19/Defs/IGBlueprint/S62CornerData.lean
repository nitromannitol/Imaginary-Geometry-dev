import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S62ChordsData

/-! Copies from `IGBlueprint/S62CornerData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def rootBanks (K : ℝ) (s : Side) (u : ℂ) (h : HField) :=
  geometricBanks K (s.rootWord K) (-u⁻¹) (rootSigned K 0 h)

end IGBlueprint

end

end
