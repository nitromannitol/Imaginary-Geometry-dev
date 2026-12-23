import IGBlueprint.Lib.N72_11FinAsm
import IGBlueprint.Lib.N72_11FinTail
import IGBlueprint.Lib.N72_11FinLate
import IGBlueprint.Lib.N72_11FinChart
import IGBlueprint.Lib.N72_11FinNear

/-!
# Node 72.11: threshold on an old outer bank

`n72_11`: **`Stm72_11`**, the corrected and agreed text, without hypotheses. The node 72.2 is not used.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_11Fin

/-- **Node 72.11** (corrected text). -/
theorem n72_11 : Stm72_11 := assemble tailStep lateStep chartStep nearStep

end IGBlueprint.Lib.N72_11Fin
