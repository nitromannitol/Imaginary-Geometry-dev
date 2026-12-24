import IGBlueprint.Lib.N79_1CmnShiPst
import IGBlueprint.Lib.N79_1CmnShiStp
import IGBlueprint.Lib.N79_1CmnInn

/-!
# Node 79.1, `InnerEdge`: `PullStep` and `ShiftStep` are proved

What is left is `StopStep` and the two texts `lines_nested`, `ref_follows` of `GaLines79`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1CmnShi

open IGBlueprint N79_1Cmn N79_1CmnInn

theorem innerEdge_of_stop (hStop : StopStep) (hNest : NestedLines) (hFol : RefFollows) :
    ∀ p : PairParameters, p.good → InnerEdge p :=
  innerEdge_of_open hStop pullStep shiftStep hNest hFol

end IGBlueprint.Lib.N79_1CmnShi
