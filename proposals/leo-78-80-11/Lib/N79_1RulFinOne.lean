import IGBlueprint.Lib.N79_1RulFinTwo
import IGBlueprint.Lib.N79_1RulWstCap

/-!
# Node 79.1, step 1b: `crossing_rules` from the last open part, `PastRun`
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1

/-- **`crossing_rules` from the last open part.** -/
theorem crossing_rules_of_past (h : N79_1RulWst.PastRun) : type_of% @IGBlueprint.crossing_rules := crossing_rules_of_two N79_1RulWst.stopRun h

/-- Two lines are ordered when one of them lands in its receiver. -/
theorem orderedReceived_of_past (h : N79_1RulWst.PastRun) (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : N79_1Ord.OrderedReceived p := orderedReceived_of_two N79_1RulWst.stopRun h p hp hL

end IGBlueprint.Lib.N79_1
