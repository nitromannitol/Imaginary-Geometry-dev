import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S62JumpsData

/-! Copies from `IGBlueprint/S62ChordsData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Physical θ ∈ [π/2,3π/2]. Both the boundary data and field
are centered in the outward chart before inserting θ-π. -/
def outwardArrival (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (g : HField) : Arrival :=
  ⟨dual K,θ-π,w.outerSteps K,-u⁻¹,centeredOut (dual K) g⟩

end IGBlueprint

end

end
