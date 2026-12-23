import IGBlueprint.Lib.N79_1FomAsm
import IGBlueprint.Lib.N79_1FoyEnd
import IGBlueprint.Lib.N79_1Fop
import IGBlueprint.Lib.N79_1FoeTop
import IGBlueprint.Lib.N79_1Fok
import IGBlueprint.Lib.N79_1Fol

/-!
# Node 79.1, the second line: moving the marked point

All five parts of `ForeMoveStep` are proved; this file joins them.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Fom

theorem foreMoveStep : N79_1Fof.ForeMoveStep :=
  foreMoveStep_of N79_1Foy.layerStep (N79_1Fop.pathMoveStep_of N79_1Foy.layerStep N79_1Fok.kernelStep N79_1Fol.flowStep)
    (N79_1Foe.meanMoveStep_of N79_1Fok.kernelStep)

end IGBlueprint.Lib.N79_1Fom
