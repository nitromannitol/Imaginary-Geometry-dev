import IGBlueprint.Lib.Stm52_1
import IGBlueprint.Lib.N52_1FinFine
import IGBlueprint.Lib.N52_1FinBoxC
import IGBlueprint.Lib.N52_1FinSor

/-!
# Node 52.1 from its last two steps

`n52_1_rest`: steps 1 (`fineGates`), 2 (`boxes`) and 3 (`sorted`) are proved; the node follows from steps 4 and 5.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint

/-- **Node 52.1 from `Heights` and `Law`.** -/
theorem n52_1_rest (h4 : ∀ k, flowing k → Heights k) (h5 : ∀ k, flowing k → Law k) : IGBlueprint.Lib.Stm.n52_1 :=
  n52_1_from (fun _ hk => fineGates hk) (fun _ hp hq => boxes hp hq) (fun _ hp hq => sorted hp hq) h4 h5

end IGBlueprint.Lib.N52_1Fin
