import IGBlueprint.Lib.N79_1TrwTrn
import IGBlueprint.Lib.N79_1TrwWgt
import IGBlueprint.Lib.N79_1TrwHit
import IGBlueprint.Lib.N79_1TrwMis

/-!
# Second line of node 79.1: the four parts `TurnAt`, `MissAt`, `WeightAt`, `HitAt`

`turnAt_true`, `weightAt_true`, `hitAt_true` need only the followed line in a disk, `DiskFollowAt true`; `missAt_true` needs only the clause at the fresh contacts, `FreshAt true`.
`followsEdgeAt_true_of`: with them `FollowsEdgeAt true` needs `DiskFollowAt true`, `ZeroAt true`, `FreshAt true` and the three `Stay` parts.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint.Lib.N79_1FedSnd

theorem turnAt_true (h : DiskFollowAt true) : TurnAt true := turnAt_of true h

theorem missAt_true (h : FreshAt true) : MissAt true := missAt_of h

theorem weightAt_true (h : DiskFollowAt true) : WeightAt true := weightAt_of (tailTrue_of h)

theorem hitAt_true (h : DiskFollowAt true) : HitAt true := hitAt_of (tailTrue_of h) cornerStep

/-- **`FollowsEdgeAt true`** from the parts which are proved elsewhere. -/
theorem followsEdgeAt_true_of (h : DiskFollowAt true) (h0 : ZeroAt true) (h1 : FreshAt true) (g1 : StayInAt true) (g2 : StayFreshAt true)
    (g3 : StayRepeatAt true) : FollowsEdgeAt true :=
  followsEdgeAt_of h0 h1 (turnAt_true h) (missAt_true h1) (weightAt_true h) (hitAt_true h) g1 g2 g3

/-! The same from `DiskRefAt true`, the followed line only for the words of the cuts: this is what `fore_followed` gives. -/

theorem weightAt_ref (h : DiskRefAt true) : WeightAt true := weightAt_of (tailTrue_ref h)

theorem hitAt_ref (h : DiskRefAt true) : HitAt true := hitAt_of (tailTrue_ref h) cornerStep

/-- **`FollowsEdgeAt true`** from `DiskRefAt true` and the parts which are proved elsewhere. -/
theorem followsEdgeAt_true_ref (h : DiskRefAt true) (h0 : ZeroAt true) (h1 : FreshAt true) (g1 : StayInAt true) (g2 : StayFreshAt true)
    (g3 : StayRepeatAt true) : FollowsEdgeAt true :=
  followsEdgeAt_of h0 h1 (turnAt_ref true h) (missAt_true h1) (weightAt_ref h) (hitAt_ref h) g1 g2 g3

end IGBlueprint.Lib.N79_1Trw
