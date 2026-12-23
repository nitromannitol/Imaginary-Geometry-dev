import IGBlueprint.Lib.N31_7Fin
import IGBlueprint.Lib.Stm31_8
import IGBlueprint.Lib.N31_8FinAsm
import IGBlueprint.Lib.N31_8FinJump
import IGBlueprint.Lib.N31_8FinComplete
import IGBlueprint.Lib.N31_8FinRules
import IGBlueprint.Lib.N31_8FinExtra
import IGBlueprint.Lib.N31_8FinLocal
import IGBlueprint.S31Banks
import IGBlueprint.S31InverseData

/-!
# Node 31.8: recovery of the field from the geometries

All steps of `n31_8_of_steps` are proved, with the sealed nodes 31.5 and 31.7. `n31_8` is the frozen statement.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint

/-- **The frozen statement from 31.5 and 31.7.** -/
theorem n31_8_of (h5 : Frozen31_5) (h7 : Frozen31_7) : IGBlueprint.Lib.Stm.n31_8 :=
  n31_8_of_steps (skeleton h7) localLaw complete (planeBanks h5) jumpArc glue pairs

/-- **Node 31.8.** -/
theorem n31_8 : IGBlueprint.Lib.Stm.n31_8 := n31_8_of @IGBlueprint.n31_5 IGBlueprint.Lib.N31_7Fin.n31_7

end IGBlueprint.Lib.N31_8Fin
