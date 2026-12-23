import IGBlueprint.Lib.N79_1FedPteRot
import IGBlueprint.Lib.N79_1FedPtcTop
import IGBlueprint.Lib.N79_1FedPtaDrn
import IGBlueprint.Lib.N79_1FedSnd

/-!
# Node 79.1: `follows_edge` for the first line from `RawFlatS` and `DiskFollowStep`

`DoorRunS κ` is proved for some `κ > 0` (`exists_doorRunS`), and `lateDoorS_of_parts` gives `LateDoorS κ` from it.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.Lib.N79_1Fed

theorem exists_lateDoorS : ∃ κ : ℝ, 0 < κ ∧ N79_1FedPte.LateDoorS κ := by
  obtain ⟨κ, hκ, h⟩ := N79_1FedPta.exists_doorRunS
  exact ⟨κ, hκ, N79_1FedPtc.lateDoorS_of_parts h⟩

/-- **`follows_edge` (first line), word by word**, from the two last open parts. -/
theorem follows_edge_of_raw (h2 : N79_1FedPte.RawFlatS) (hD : DiskFollowStep) : type_of% @QLines.follows_edge := by
  obtain ⟨κ, hκ, h⟩ := exists_lateDoorS
  exact N79_1FedPte.follows_edge_of_side hκ h h2 hD

theorem followsEdgeAt_first (h2 : N79_1FedPte.RawFlatS) (hD : DiskFollowStep) : FollowsEdgeAt false :=
  followsEdgeAt_false.2 (follows_edge_of_raw h2 hD)

end IGBlueprint.Lib.N79_1FedSnd
