import IGBlueprint.Lib.N79_1RulWstTop
import IGBlueprint.Lib.N79_1RulWstThr
import IGBlueprint.Lib.N79_1RulWstRul

/-!
# Step 1b of 79.1: `StopRun` from the clock `CapStep` alone
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1RulWst

/-- Parts C and D are put in. -/
theorem stopRun_of_cap (hB : CapStep) : StopRun := stopRun_of hB thrStep ruleStep

end IGBlueprint.Lib.N79_1RulWst
