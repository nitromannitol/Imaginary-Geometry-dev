import IGBlueprint.Lib.Stm52_1
import IGBlueprint.Lib.N52_1FinTop
import IGBlueprint.Lib.N52_1FinHei
import IGBlueprint.Lib.N52_1FinLaw

/-!
# Node 52.1

`n52_1`: the frozen statement, from the proved steps 1 to 5.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint

/-- **Node 52.1.** -/
theorem n52_1 : IGBlueprint.Lib.Stm.n52_1 := n52_1_rest (fun k _ => heights k) fun _ hk => law hk

end IGBlueprint.Lib.N52_1Fin
