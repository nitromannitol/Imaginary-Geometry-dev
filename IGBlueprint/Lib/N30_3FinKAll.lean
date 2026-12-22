import IGBlueprint.Lib.N30_3FinKB
import IGBlueprint.Lib.N30_3FinGd
import IGBlueprint.Lib.N30_3FinHr
import IGBlueprint.Lib.N30_3FinEb

/-!
# Node 30.3: the kernel exists, without hypotheses
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N30_3Fin

/-- **`KernAll`**, from the proved steps. -/
theorem kernAll : KernAll := kern_all N30_3FinEb.ext_back N30_3FinHr.hit_read greenDist

end IGBlueprint.Lib.N30_3Fin
