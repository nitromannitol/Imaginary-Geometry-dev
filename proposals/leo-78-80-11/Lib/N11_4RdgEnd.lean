import IGBlueprint.Lib.N11_4RdgRoot
import IGBlueprint.Lib.N11_4RflRoot
import IGBlueprint.Lib.N11_4Rch
import IGBlueprint.Lib.N11_4RchBase
import IGBlueprint.Lib.N11_4RdgMeas
import IGBlueprint.Lib.N11_4Rga
import IGBlueprint.Lib.N11_4RdgMark
import IGBlueprint.Lib.N11_4RdgRev
import IGBlueprint.Lib.N11_4RdgRoom
import IGBlueprint.Lib.N11_4RusRoot

/-!
# Node 11.4: the departure of the redrawn chord

`redrawDesign`: all nine parts are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Rdg

theorem redrawDesign : IGBlueprint.Lib.N11_4Fre.RedrawDesign :=
  redrawDesign_of_steps IGBlueprint.Lib.N11_4Rfl.flankStep IGBlueprint.Lib.N11_4Rch.baseStep' IGBlueprint.Lib.N11_4Rch.chartStepR
    measStep IGBlueprint.Lib.N11_4Rga.gateStepU IGBlueprint.Lib.N11_4Rdg.markStepU reverseStepU
    IGBlueprint.Lib.N11_4Rdg.frontRoomStepU N11_4Rus.useStepA

end IGBlueprint.Lib.N11_4Rdg
