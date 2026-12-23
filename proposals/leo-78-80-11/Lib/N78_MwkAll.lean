import IGBlueprint.Lib.N78_MwkFin
import IGBlueprint.Lib.N78_MccFin

/-!
# Node 78.1, the Markov step: `LinesLocal'`, no hypothesis left

`catchContStep` (`N78_MccFin`) is put into `linesLocal'_of`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mwk

open IGBlueprint IGBlueprint.E3

/-- **`ContToBankStep`**, word for word. -/
theorem contToBankStep : N78_Mob.ContToBankStep := contToBankStep_of N78_Mcc.catchContStep

/-- **`LinesLocal'`.** -/
theorem linesLocal' : LinesLocal' := linesLocal'_of N78_Mcc.catchContStep

end IGBlueprint.Lib.N78_Mwk
