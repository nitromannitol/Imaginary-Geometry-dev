import IGBlueprint.Lib.N69_2FinGstMai
import IGBlueprint.Lib.N69_2FinStaSea

/-!
# Node 69.2: `BankStep`

**`bankStep`**: `BankStep` from the start at the seam (`SeamGerm`) and the starts at the ports (`PortGerm`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **`BankStep`** from the two starts. -/
theorem bankStep (I : N68_1Fin.Inps) (h1 : SeamGerm) (h2 : PortGerm) : BankStep := bankStep_of_steps I (startStep_of I (seamPass I) h1 h2) (goStep I)

end IGBlueprint.Lib.N69_2Fin
