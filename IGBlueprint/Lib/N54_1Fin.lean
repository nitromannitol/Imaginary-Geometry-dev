import IGBlueprint.Lib.Stm54_1
import IGBlueprint.Lib.N54_1FinGate
import IGBlueprint.Lib.N54_1FinReach
import IGBlueprint.Lib.N52_1FinBoxC
import IGBlueprint.Lib.N52_1FinSor
import IGBlueprint.Lib.N52_1FinHei

/-!
# Node 54.1: hitting the further intersection on the outer side

`n54_1`: the frozen statement, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint

/-- **Node 54.1.** -/
theorem n54_1 : IGBlueprint.Lib.Stm.n54_1 :=
  n54_1_from (fun _ _ hk hb => gateShore hk hb) (fun k b _ _ => carry k b) (fun _ _ hk hb hu => shoreReach hk hb hu)
    (fun _ hp hq => N52_1Fin.boxes hp hq) (fun _ hp hq => N52_1Fin.sorted hp hq) fun k _ => N52_1Fin.heights k

end IGBlueprint.Lib.N54_1Fin
