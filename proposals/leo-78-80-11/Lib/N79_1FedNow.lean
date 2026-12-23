import IGBlueprint.Lib.N79_1FedPtdEnd
import IGBlueprint.Lib.N79_1FedJrtEnd
import IGBlueprint.Lib.N79_1FedCrtEnd
import IGBlueprint.Lib.N79_1FedLor
import IGBlueprint.Lib.N79_1FedSdr
import IGBlueprint.Lib.N79_1FedBev
import IGBlueprint.Lib.N79_1FedRwfTop
import IGBlueprint.Lib.N79_1FedRwc
import IGBlueprint.Lib.N79_1FedRwb
import IGBlueprint.Lib.N79_1FedRwa
import IGBlueprint.Lib.N79_1FedRwe
import IGBlueprint.Lib.N79_1FedRwlTop
import IGBlueprint.Lib.N79_1FedPtdLdr
import IGBlueprint.Lib.N79_1FedPdcTop
import IGBlueprint.Lib.N79_1FedPdt
import IGBlueprint.Lib.N79_1FedPdm
import IGBlueprint.Lib.N79_1FedPdl
import IGBlueprint.Lib.N79_1FedPdw
import IGBlueprint.Lib.N79_1FedPdwCod

/-! # The part of `follows_edge` at a repeated contact, from what is still open -/

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedRwf

/-- The law of the line given the wall. -/
theorem rawFlat : N79_1FedRwd.RawFlat :=
  rawFlat_of_parts N79_1FedRwc.chartPart N79_1FedRwb.branchPart N79_1FedRwa.arcPart IGBlueprint.Lib.N79_1FedRwl.linePart eventPart

/-- What is open: `DoorRun κ` and `StayRule` (the law of the path given its past); `DiskFollowStep` is `disk_followed`. -/
theorem stayHold_now {κ : ℝ} (hκ : 0 < κ) (hD : DiskFollowStep) (g1 : DoorRun κ) (g2 : StayRule) : StayRepeatHold :=
  stayHold_of_parts hκ (lateDoor_of_parts N79_1FedPdc.doorChart N79_1FedPdm.doorMarks N79_1FedPdt.doorTurn N79_1FedPdl.doorLaw g1 g2 N79_1FedPdw.lateMeas N79_1FedPdw.wallCode)
    rawFlat (N79_1FedJrt.joinRoot_of hD) (N79_1FedCrt.copyRoot_of hD) N79_1FedLor.liftOrder N79_1FedSdr.sideDoor (N79_1FedBev.lateEvent κ)

end IGBlueprint.Lib.N79_1Fed
