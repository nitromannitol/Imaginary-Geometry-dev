import IGBlueprint.Lib.Stm31_1
import IGBlueprint.Lib.N31_1FinAsm
import IGBlueprint.Lib.N31_1FinCoreEst
import IGBlueprint.Lib.N31_1FinN4A
import IGBlueprint.Lib.N31_1FinN4B
import IGBlueprint.Lib.N31_1FinN5
import IGBlueprint.Lib.N31_1FinN6
import IGBlueprint.S27Common
import IGBlueprint.S28Returns

/-!
# Node 31.1 from the estimate for separated windows

`n31_1_wt`: the frozen statement of 31.1, conditional on `WindowTrials` only. The other pieces are proved, and 27.5 and 28.2
are the sealed theorems.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 31.1, conditional on `WindowTrials`.** -/
theorem n31_1_wt (hWT : WindowTrials) : IGBlueprint.Lib.Stm.n31_1 :=
  n31_1_asm (coreEst_of IGBlueprint.n27_5 IGBlueprint.n28_2 liftLaw hWT) joinedLaw hubOfCore netsOfHub exitsOfHub exitTransfer
    IGBlueprint.n27_5 IGBlueprint.n28_2

end IGBlueprint.Lib.N31_1Fin
