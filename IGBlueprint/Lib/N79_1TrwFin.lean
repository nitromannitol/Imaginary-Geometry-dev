import IGBlueprint.Lib.N79_1TrwTop
import IGBlueprint.Lib.N79_1FedSnfKer

/-!
# Second line of node 79.1: `MissAt true` without a hypothesis

`missAt_proved`: with `N79_1FedSnf.freshAt_true` the part `MissAt true` is proved.
`followsEdgeAt_true_rest`: what is left for `FollowsEdgeAt true` are `DiskRefAt true` and the three `Stay` parts.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint.Lib.N79_1FedSnd

/-- **`MissAt true`.** -/
theorem missAt_proved : MissAt true := missAt_true N79_1FedSnf.freshAt_true

/-- **`FollowsEdgeAt true`** from the followed line in the disk and the three `Stay` parts. -/
theorem followsEdgeAt_true_rest (h : DiskRefAt true) (g1 : StayInAt true) (g2 : StayFreshAt true) (g3 : StayRepeatAt true) : FollowsEdgeAt true :=
  followsEdgeAt_true_ref h N79_1FedSnf.zeroAt_true N79_1FedSnf.freshAt_true g1 g2 g3

end IGBlueprint.Lib.N79_1Trw
