import IGBlueprint.Lib.N79_1FedStyFre
import IGBlueprint.Lib.N79_1FedTop
import IGBlueprint.Lib.N79_1FedCha
import IGBlueprint.Lib.N79_1FedConTop

/-!
# `follows_edge` of node 79.1: `StayFreshStep`

`stayFreshStep`, without hypotheses: from `fresh_of` with `contactStep` and `chartStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Fed

/-- **At fresh contacts the path stays on the line.** -/
theorem stayFreshStep : StayFreshStep := stayFreshStep_of (fresh_of N79_1FedCon.contactStep chartStep)

end IGBlueprint.Lib.N79_1Fed
