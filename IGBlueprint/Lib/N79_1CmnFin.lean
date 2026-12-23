import IGBlueprint.Lib.N79_1CmnShi
import IGBlueprint.Lib.N79_1CmnStp
import IGBlueprint.Lib.N79_1CmnHar
import IGBlueprint.Lib.N79_1CmnFld
import IGBlueprint.Lib.N79_1CmnRng
import IGBlueprint.Lib.N79_1CmnOut
import IGBlueprint.Lib.N79_1CmnAsm

/-!
# Node 79.1: the mean of the grown cut

`CutMean` of `Markov79` from `CutLocal`, `DiscMarkov`, `lines_nested` and `ref_follows`. Everything else is proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1

theorem cutMean_of (hNest : N79_1CmnInn.NestedLines) (hFol : N79_1CmnInn.RefFollows) (p : PairParameters) (hp : p.good)
    (hloc : QMarkov.CutLocal p) (hdm : QMarkov.DiscMarkov p) : QMarkov.CutMean p :=
  N79_1Cmn.cutMean_of_parts (N79_1CmnHar.harmonicPart p) (N79_1CmnShi.innerEdge_of_stop N79_1CmnStp.stopStep hNest hFol p hp) N79_1Cmn.fieldEdge
    N79_1Cmn.ringZero (N79_1Cmn.outerEdge p) hloc hdm

end IGBlueprint.Lib.N79_1
