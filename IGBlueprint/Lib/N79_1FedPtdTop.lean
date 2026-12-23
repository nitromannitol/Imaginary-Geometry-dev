import IGBlueprint.Lib.N79_1FedPtdDrn
import IGBlueprint.Lib.N79_1FedNow

/-!
# Node 79.1: `LateDoor` and `StayRepeatHold` from `StayEdge`

`DoorRun` is proved for one `κ > 0` (`exists_doorRun`). With the other parts only `StayEdge` remains: the rule for two lines at a real point.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.Lib.N79_1Fed

/-- `LateDoor` for some `κ > 0`, from `StayEdge`. -/
theorem lateDoor_of_stay (h : StayEdge) : ∃ κ : ℝ, 0 < κ ∧ LateDoor κ := by
  obtain ⟨κ, hκ, hr⟩ := exists_doorRun
  exact ⟨κ, hκ, lateDoor_of_edge N79_1FedPdc.doorChart N79_1FedPdm.doorMarks N79_1FedPdt.doorTurn N79_1FedPdl.doorLaw hr h N79_1FedPdw.lateMeas N79_1FedPdw.wallCode⟩

/-- `StayRepeatHold` from `StayEdge` and `DiskFollowStep`. -/
theorem stayHold_of_stay (h : StayEdge) (hD : DiskFollowStep) : StayRepeatHold := by
  obtain ⟨κ, hκ, hl⟩ := lateDoor_of_stay h
  exact stayHold_of_parts hκ hl rawFlat (N79_1FedJrt.joinRoot_of hD) (N79_1FedCrt.copyRoot_of hD) N79_1FedLor.liftOrder N79_1FedSdr.sideDoor (N79_1FedBev.lateEvent κ)

end IGBlueprint.Lib.N79_1FedPtd
