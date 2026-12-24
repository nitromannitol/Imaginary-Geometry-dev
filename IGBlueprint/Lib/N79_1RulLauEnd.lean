import IGBlueprint.Lib.N79_1RulLauFin
import IGBlueprint.Lib.N79_1RulEdm

/-!
# `LaunchStep`

From `edgeFieldStep` (`N79_1RulLauStr`) and `edgeMeanStep` (`N79_1RulEdm`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Rul.Lau

/-- **`LaunchStep`**, a part of the rail and of the sure step of node 79.1. -/
theorem launchStep : Rai.LaunchStep := launchStep_of_mean N79_1Edm.edgeMeanStep

end IGBlueprint.Lib.N79_1Rul.Lau
