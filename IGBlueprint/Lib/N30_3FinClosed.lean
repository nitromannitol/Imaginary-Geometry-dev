import IGBlueprint.Lib.Stm30_3
import IGBlueprint.Lib.N30_3Fin
import IGBlueprint.Lib.N30_3FinLi
import IGBlueprint.Lib.N30_3FinTd

/-!
# Node 30.3, closed

All inputs of `n30_3_of_limit` and `limit_step_of` are theorems.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N30_3Fin

/-- **The law at a limit of records.** -/
theorem limit_step : LimitStep := N30_3FinLi.limit_step_of N30_3FinTd.tilt_down

/-- **Node 30.3**, the frozen statement. -/
theorem n30_3 : IGBlueprint.Lib.Stm.n30_3 := n30_3_of_limit limit_step

end IGBlueprint.Lib.N30_3Fin
