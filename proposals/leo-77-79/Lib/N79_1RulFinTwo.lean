import IGBlueprint.Lib.N79_1RulFin
import IGBlueprint.Lib.N79_1RulLauEnd
import IGBlueprint.Lib.N79_1RulAptTop
import IGBlueprint.Lib.N79_1OrdFin

/-!
# Node 79.1, step 1b: `crossing_rules` from the two parts which are still open

Open: `StopRun` and `PastRun`, the two parts of `MoveStep`. The same two parts give the order of two landed lines (`orderedReceived`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1

/-- **`crossing_rules` from the two open parts.** -/
theorem crossing_rules_of_two (h1 : N79_1RulWst.StopRun) (h3 : N79_1RulWst.PastRun) : type_of% @IGBlueprint.crossing_rules :=
  crossing_rules_of_four N79_1Rul.Lau.launchStep h1 h3 (N79_1RulApt.apartStep_of_launch N79_1Rul.Lau.launchStep (moveStep h1 h3))

/-- Two lines are ordered when one of them lands in its receiver. -/
theorem orderedReceived_of_two (h1 : N79_1RulWst.StopRun) (h3 : N79_1RulWst.PastRun) (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : N79_1Ord.OrderedReceived p :=
  N79_1Ord.orderedReceived_of (lawStep N79_1Rul.Lau.launchStep) (levelStep N79_1Rul.Lau.launchStep) (moveStep h1 h3) p hp hL

end IGBlueprint.Lib.N79_1
