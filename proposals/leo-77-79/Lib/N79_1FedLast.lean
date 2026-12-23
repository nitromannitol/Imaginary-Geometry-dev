import IGBlueprint.Lib.N79_1FedWgtAsm
import IGBlueprint.Lib.N79_1FedEnd
import IGBlueprint.Lib.N79_1FedTaiEnd
import IGBlueprint.Lib.N79_1FedFilHit
import IGBlueprint.Lib.N79_1FedRchPkt
import IGBlueprint.Lib.GaLines79

/-!
# Node 79.1: `follows_edge` from the two last open statements

The statement `QLines.follows_edge` is the one of group A, word by word. `DiskFollowStep` is the followed line in a disk (`disk_followed`), `StayRepeatStep` the stay at a repeated contact.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Fed

theorem repeatStep_of_two (h1 : DiskFollowStep) (h4 : StayRepeatStep) : RepeatStep :=
  N79_1FedWgt.repeat_of_hold (turnStep_of h1 transportStep) (N79_1FedWgt.weightHold_of (tailStep_of h1))
    (N79_1FedFil.hitStep_of_pock h1 N79_1FedRch.pockStep) (stayInStep_of_disk h1) h4

theorem follows_edge_of_two (h1 : DiskFollowStep) (h4 : StayRepeatStep) : type_of% @QLines.follows_edge :=
  follows_edge_of (repeatStep_of_two h1 h4)

end IGBlueprint.Lib.N79_1Fed
