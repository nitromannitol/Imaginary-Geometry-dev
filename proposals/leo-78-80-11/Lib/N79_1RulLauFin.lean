import IGBlueprint.Lib.N79_1RulLauStr
import IGBlueprint.Lib.N79_1RulLauHgt

/-!
# `LaunchStep` from `EdgeMeanStep`

`edgeFieldStep` is proved in `N79_1RulLauStr`. So `LaunchStep` follows from the one part `EdgeMeanStep`: a line of the edge is a local set.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Rul.Lau

/-- **`LaunchStep` from the mean at a line of the edge.** -/
theorem launchStep_of_mean (hM : EdgeMeanStep) : Rai.LaunchStep := launchStep_of_parts edgeFieldStep hM

end IGBlueprint.Lib.N79_1Rul.Lau
