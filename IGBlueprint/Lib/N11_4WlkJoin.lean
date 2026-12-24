import IGBlueprint.Lib.N11_4WlkRoot
import IGBlueprint.Lib.N11_4WlkFlk
import IGBlueprint.Lib.N11_4WlkRbaRoot
import IGBlueprint.Lib.N11_4WlkRch
import IGBlueprint.Lib.N11_4WlkMeas
import IGBlueprint.Lib.N11_4WlkRga
import IGBlueprint.Lib.N11_4WlkMark
import IGBlueprint.Lib.N11_4WlkRev
import IGBlueprint.Lib.N11_4WlkRoom
import IGBlueprint.Lib.N11_4WlkRusRoot

/-!
# Node 11.4: `WalkDesign`

The nine parts put into the assembly `walkDesign_of_steps`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4Fre

/-- **The departure of a walk.** -/
theorem walkDesign : WalkDesign :=
  walkDesign_of_steps walkFlankStep Rba.baseStepG Rch.chartStepG Rdg.measStepG Rga.gateStepG markStepG reverseStepG
    frontRoomStepG Rus.useStepG

end IGBlueprint.Lib.N11_4Wlk
