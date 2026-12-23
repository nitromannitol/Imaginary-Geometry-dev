import IGBlueprint.Lib.N79_1CmnInnAsm
import IGBlueprint.Lib.N79_1CmnInnLaw
import IGBlueprint.Lib.N79_1CmnInnMea

/-!
# Node 79.1, `InnerEdge`: what is left

`StopLaw` and `MeanStep` are proved; `InnerEdge` follows from the three parts `StopStep`, `PullStep`, `ShiftStep` and the two open texts
`lines_nested`, `ref_follows` of `GaLines79`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1CmnInn

open IGBlueprint N79_1Cmn

theorem innerEdge_of_open (hStop : StopStep) (hPull : PullStep) (hShift : ShiftStep) (hNest : NestedLines) (hFol : RefFollows) :
    ∀ p : PairParameters, p.good → InnerEdge p :=
  innerEdge_of_parts hStop stopLaw hPull hShift meanStep hNest hFol

end IGBlueprint.Lib.N79_1CmnInn
