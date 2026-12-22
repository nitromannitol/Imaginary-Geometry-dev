import IGBlueprint.Lib.Stm56_3
import IGBlueprint.Lib.N56_3FinGate
import IGBlueprint.Lib.N56_3FinCell
import IGBlueprint.Lib.N56_3FinLaw
import IGBlueprint.Lib.N52_1FinBoxC
import IGBlueprint.Lib.N52_1FinSor
import IGBlueprint.Lib.N52_1FinHei

/-!
# Node 56.3: contact dimension on a uniformized bank

`n56_3`: the frozen statement, from the four steps of `N56_3FinDefs` and the steps `boxes`, `sorted`, `heights` of node 52.1.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N56_3Fin

/-- **Node 56.3.** -/
theorem n56_3 : IGBlueprint.Lib.Stm.n56_3 :=
  n56_3_from (fun _ hk => rimGates hk) (fun _ hp hq => N52_1Fin.boxes hp hq) (fun _ hp hq => N52_1Fin.sorted hp hq)
    (fun k _ => N52_1Fin.heights k) (fun _ hk => rimCells hk) rimLaw

end IGBlueprint.Lib.N56_3Fin
