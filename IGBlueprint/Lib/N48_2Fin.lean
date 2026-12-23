import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N48_2FinTop
import IGBlueprint.Lib.N48_2FinPrj

/-!
# Node 48.2: surviving field at visits of a reversed block

`dev48_2_of`: the statement from 34.4 and 36.2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint

/-- **Node 48.2.** -/
theorem dev48_2_of (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : N48_3Fin.Dev48_2 :=
  dev48_2_from prjStep h34 h36

end IGBlueprint.Lib.N48_2Fin
