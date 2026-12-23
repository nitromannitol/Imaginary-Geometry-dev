import IGBlueprint.Lib.N79_1RulPstAsm
import IGBlueprint.Lib.N79_1RulPstValEnd

/-!
# Step 1b of 79.1: `PastRun` holds

All five parts are proved: `moverStep`, `clockStep`, `pairLocStep_of`, `valueStep`, `condStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1RulPst

/-- **`PastRun`.** -/
theorem pastRun : IGBlueprint.Lib.N79_1RulWst.PastRun := pastRun_of_value N79_1RulPstVal.valueStep

end IGBlueprint.Lib.N79_1RulPst
