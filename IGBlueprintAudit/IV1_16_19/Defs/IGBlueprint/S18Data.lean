import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Walk
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Pockets
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings

/-! Copies from `IGBlueprint/S18Data.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Coordinates for the closed Jordan representative, including
the boundary value of the chart at infinity. -/
def cayley (p : Sph) : ℂ :=
  p.elim 1 (fun z => (z-Complex.I)/(z+Complex.I))

end IGBlueprint

end

end
