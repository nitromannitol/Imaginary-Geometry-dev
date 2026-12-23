import IGBlueprint.Lib.N79_1FedStyIn
import IGBlueprint.Lib.N79_1FedStyTop
import IGBlueprint.Lib.N79_1FedStyTsp
import IGBlueprint.Lib.N79_1FedRepCol

/-!
# `follows_edge` of node 79.1: `StayInStep`

`stayInStep_of_disk`: from `DiskFollowStep`, the one open input (the text of `GaLines79.disk_followed`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Fed

/-- The rays along the reference line in the collar. -/
theorem innerStep_of (hD : DiskFollowStep) : InnerStep := fun p I hp hI hs ht x hx L hL =>
  (follows_collar_of hD transportStep p I hp hI hs ht x hx L hL).mono fun _ hy A hA h hh => hy A hA h hh

/-- **At times in the strip the path stays on the line**, from the rays of the disk field. -/
theorem stayInStep_of_disk (hD : DiskFollowStep) : StayInStep := stayInStep_of (innerStep_of hD)

end IGBlueprint.Lib.N79_1Fed
