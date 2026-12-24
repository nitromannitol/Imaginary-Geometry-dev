import IGBlueprint.Lib.N78_MwkTop
import IGBlueprint.Lib.N78_MwkLnd
import IGBlueprint.Lib.N78_Mrl

/-!
# Node 78.1, the Markov step: `LinesLocal'` from `CatchContStep`

`landStep` is the copy without `GaLines79`. `N78_Mrl` (`realStep`) still imports `GaLines79`; `linesLocal'_two` does without it.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mwk

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mom IGBlueprint.Lib.N78_Mld

/-- **The new clause.** -/
theorem bankAgree_of_catch (h : CatchContStep) : BankAgreeStep := bankAgree_three N78_MwkLand.landStep N78_Mrl.realStep h

/-- **`ContToBankStep`**, word for word. -/
theorem contToBankStep_of (h : CatchContStep) : N78_Mob.ContToBankStep := contToBank_three N78_MwkLand.landStep N78_Mrl.realStep h

/-- **`OneContinueStep'`.** -/
theorem oneContinueStep' (h : CatchContStep) : OneContinueStep' := oneContinueStep'_three N78_MwkLand.landStep N78_Mrl.realStep h

/-- **`LinesLocal'`.** -/
theorem linesLocal'_of (h : CatchContStep) : LinesLocal' := linesLocal'_three N78_MwkLand.landStep N78_Mrl.realStep h

end IGBlueprint.Lib.N78_Mwk
