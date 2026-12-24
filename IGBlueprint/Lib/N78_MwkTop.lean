import IGBlueprint.Lib.N78_MwkEnd
import IGBlueprint.Lib.N78_MwkLnd
import IGBlueprint.Lib.N78_MldJon
import IGBlueprint.Lib.N78_MbgTop
import IGBlueprint.Lib.N78_MsgFin
import IGBlueprint.Lib.N78_Msf
import IGBlueprint.Lib.N78_MsaFin
import IGBlueprint.Lib.N78_MthRad
import IGBlueprint.Lib.N78_MobTxt

/-!
# Node 78.1, the Markov step: `LinesLocal'` from `LandStep`, `RealStep`, `CatchContStep`

Everything else is proved and put in. In `linesLocal'_two` also `LandStep` (`N78_MwkLnd`). `RealStep` is proved too (`N78_Mrl`), but its file imports `GaLines79`, which has
open theorems; so it is a hypothesis here, and is put in in `N78_MwkFin`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mwk

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mom IGBlueprint.Lib.N78_Mld

/-- **`JoinReadStep`.** -/
theorem joinReadStep : N78_Mco.JoinReadStep := N78_Mse.joinRead_two N78_Msg.greenStep N78_Msf.fluctStep

/-- The new clause from the three statements. -/
theorem bankAgree_three (h1 : LandStep) (h2 : RealStep) (h3 : CatchContStep) : BankAgreeStep :=
  bankAgree_of h1 N78_Msh.shapeStep (beginStep_of_catch h2 N78_Mbg.catchLineStep h3) N78_Mir.innerStep h2

/-- `ContToBankStep`, word for word. -/
theorem contToBank_three (h1 : LandStep) (h2 : RealStep) (h3 : CatchContStep) : N78_Mob.ContToBankStep := toBank_of (bankAgree_three h1 h2 h3)

theorem oneContinueStep'_three (h1 : LandStep) (h2 : RealStep) (h3 : CatchContStep) : OneContinueStep' :=
  oneContinueStep'_of N78_Mth.seedThin (bankAgree_three h1 h2 h3)

theorem linesLocal'_three (h1 : LandStep) (h2 : RealStep) (h3 : CatchContStep) : LinesLocal' :=
  linesLocal'_of_agree N78_Mth.seedThin (bankAgree_three h1 h2 h3) joinReadStep

/-- **`LinesLocal'`** without `GaLines79`. -/
theorem linesLocal'_two (h2 : RealStep) (h3 : CatchContStep) : LinesLocal' := linesLocal'_three N78_MwkLand.landStep h2 h3

end IGBlueprint.Lib.N78_Mwk
