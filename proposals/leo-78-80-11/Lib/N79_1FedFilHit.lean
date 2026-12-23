import IGBlueprint.Lib.N79_1FedFil
import IGBlueprint.Lib.N79_1FedMrgRch
import IGBlueprint.Lib.N79_1FedRchEnd
import IGBlueprint.Lib.N79_1FedTaiEnd

/-!
# `HitStep` of node 79.1: what is left

`hitStep_of_pock`: `HitStep` from `DiskFollowStep` (through `TailStep`) and the chart `PockStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1FedFil

/-- **`HitStep` from the two parts which are left.** -/
theorem hitStep_of_pock (h1 : IGBlueprint.Lib.N79_1Fed.DiskFollowStep) (h2 : N79_1FedRch.PockStep) : N79_1Fed.HitStep :=
  N79_1FedMrg.hitStep_of' (IGBlueprint.Lib.N79_1Fed.tailStep_of h1) fieldStep (N79_1FedRch.cornStep_of_pock h2)

end IGBlueprint.Lib.N79_1FedFil
