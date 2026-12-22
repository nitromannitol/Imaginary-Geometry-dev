import IGBlueprint.Lib.Stm30_3
import IGBlueprint.Lib.N30_3FinTop
import IGBlueprint.Lib.N30_3FinKAll
import IGBlueprint.Lib.N30_3FinCoStep
import IGBlueprint.Lib.N30_3FinJn
import IGBlueprint.Lib.N30_3FinRi

/-!
# Node 30.3: lattice law and a first join
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N30_3Fin

/-- **Node 30.3**, the frozen statement, from the law at a limit of records. -/
theorem n30_3_of_limit (hL : LimitStep) : IGBlueprint.Lib.Stm.n30_3 :=
  n30_3_of_parts (N30_3FinCo.compact_step_of kernAll stage_geo plateRich plateTopo) hL
    (N30_3FinJn.join_step_of stage_geo)

end IGBlueprint.Lib.N30_3Fin
