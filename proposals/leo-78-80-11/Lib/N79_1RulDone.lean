import IGBlueprint.Lib.N79_1RulFinOne
import IGBlueprint.Lib.N79_1RulPstEnd

/-!
# Node 79.1, step 1b: `crossing_rules`, proved

The statement is the one of `IGBlueprint.crossing_rules`, word by word. `orderedReceived` is the repaired form of `OrderedLines`: one of the two lines lands in its receiver.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1

/-- **The rules at a crossing** (step 1b of 79.1). -/
theorem crossing_rules : type_of% @IGBlueprint.crossing_rules := crossing_rules_of_past N79_1RulPst.pastRun

/-- **Two lines are ordered when one of them lands in its receiver.** -/
theorem orderedReceived (p : PairParameters) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) :
    N79_1Ord.OrderedReceived p := orderedReceived_of_past N79_1RulPst.pastRun p hp hL

end IGBlueprint.Lib.N79_1
