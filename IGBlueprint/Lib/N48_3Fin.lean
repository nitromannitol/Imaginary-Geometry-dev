import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N48_3FinTop
import IGBlueprint.Lib.N48_2FinPrj

/-!
# Node 48.3: closing chord of the paired block

`dev48_3_of`: the statement, from 34.4 and 36.2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N48_3Fin

/-- **Node 48.3.** -/
theorem dev48_3_of (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : Dev48_3 :=
  dev48_3_prj N48_2Fin.prjStep h34 h36

end IGBlueprint.Lib.N48_3Fin
