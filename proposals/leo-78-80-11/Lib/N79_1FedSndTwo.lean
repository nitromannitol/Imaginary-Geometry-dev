import IGBlueprint.Lib.N79_1FedSndOne
import IGBlueprint.Lib.N79_1FedPtrLin

/-!
# Node 79.1: `follows_edge` for the first line from `DiskFollowStep` alone

`RawFlatS` is proved (`N79_1FedPtr.rawFlatS`), so the followed line in a disk (`GaLines79.disk_followed`) is the only open part.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.Lib.N79_1Fed

/-- **`follows_edge` (first line), word by word**, from the followed line in a disk. -/
theorem follows_edge_of_disk (hD : DiskFollowStep) : type_of% @QLines.follows_edge := follows_edge_of_raw N79_1FedPtr.rawFlatS hD

theorem followsEdgeAt_false_of_disk (hD : DiskFollowStep) : FollowsEdgeAt false := followsEdgeAt_false.2 (follows_edge_of_disk hD)

/-- The stay at a repeated contact of the first line. -/
theorem stayRepeatHold_of_disk (hD : DiskFollowStep) : StayRepeatHold := by
  obtain ⟨κ, hκ, h⟩ := exists_lateDoorS
  exact N79_1FedPte.stayHold_of_side hκ h N79_1FedPtr.rawFlatS hD

end IGBlueprint.Lib.N79_1FedSnd
