import IGBlueprint.Lib.N79_1FedPtdAsm
import IGBlueprint.Lib.N79_1FedPtdRot
import IGBlueprint.Lib.N79_1FedRtdSpl
import IGBlueprint.Lib.N79_1FedDrlEnd
import IGBlueprint.Lib.N79_1FedVrd

/-!
# Node 79.1: the repeated contact from the open parts

`stayHold_of_parts`: `StayRepeatHold` from `LateDoor κ` and `LateEvent κ` for one `κ > 0`, `RawFlat`, and the four parts of `RootDoor`. `DoorList` and `ValueRead` are proved.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedRwd IGBlueprint.Lib.N79_1FedRtd

/-- `RootLate` from the four parts of `RootDoor`. -/
theorem rootLate_of_four (g1 : JoinRoot) (g2 : CopyRoot) (g3 : LiftOrder) (g4 : SideDoor) {κ : ℝ} (hκ : 0 < κ) : RootLate κ :=
  rootLate_of (hostStep_of g1 g2) g3 g4 hκ

/-- **`StayRepeatHold` from the open parts.** -/
theorem stayHold_of_parts {κ : ℝ} (hκ : 0 < κ) (g1 : LateDoor κ) (g2 : RawFlat) (g3 : JoinRoot) (g4 : CopyRoot) (g5 : LiftOrder) (g6 : SideDoor)
    (g7 : LateEvent κ) : StayRepeatHold :=
  stayHold_of_late g1 g2 (rootLate_of_four g3 g4 g5 g6 hκ) N79_1FedDrl.doorList N79_1FedVrd.valueRead g7

end IGBlueprint.Lib.N79_1FedPtd
