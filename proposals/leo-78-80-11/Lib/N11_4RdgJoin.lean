import IGBlueprint.Lib.N11_4RdgRoot
import IGBlueprint.Lib.N11_4RflRoot
import IGBlueprint.Lib.N11_4RchBase
import IGBlueprint.Lib.N11_4Rch
import IGBlueprint.Lib.N11_4RdgMeas
import IGBlueprint.Lib.N11_4Rga
import IGBlueprint.Lib.N11_4RdgMark
import IGBlueprint.Lib.N11_4RdgRev
import IGBlueprint.Lib.N11_4RdgRoom
import IGBlueprint.Lib.N11_4RusRoot

/-!
# Node 11.4: `RedrawDesign`

The nine parts put into the assembly `redrawDesign_of_steps`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4Fre

/-- **The departure of the redrawn chord.** -/
theorem redrawDesign : RedrawDesign :=
  redrawDesign_of_steps N11_4Rfl.flankStep N11_4Rch.baseStep' N11_4Rch.chartStepR measStep N11_4Rga.gateStepU markStepU
    reverseStepU frontRoomStepU N11_4Rus.useStepA

end IGBlueprint.Lib.N11_4Rdg
