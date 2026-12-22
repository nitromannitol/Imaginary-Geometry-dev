import IGBlueprint.Lib.N52_1FinLawCell
import IGBlueprint.Lib.N52_1FinLawNull

/-!
# Node 52.1, step 5: the law of the contacts

`law`: boxes of every size around the contacts give the dimension and the invisibility of the contacts of two ordered lines.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint

/-- **Step 5 of node 52.1.** -/
theorem law {k : ℝ} (hk : flowing k) : Law k := law_from (lawCell hk) lawDim lawNull

end IGBlueprint.Lib.N52_1Fin
