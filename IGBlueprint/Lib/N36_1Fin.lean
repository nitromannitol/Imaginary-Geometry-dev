import IGBlueprint.Lib.Stm36_1
import IGBlueprint.Lib.N36_1FinDefs
import IGBlueprint.Lib.N36_1FinSmall
import IGBlueprint.Lib.N36_1FinOrd
import IGBlueprint.Lib.N36_1FinTurn

/-!
# Node 36.1: incident graph at an open wall

The frozen statement, without open inputs. `n36_1_from` (module `N36_1FinDefs`) reduces it to three steps:
small caps at the contacts of two ordered gate lines (`smallCaps`), one ordered pair of gate lines at the
contact with any prescribed test (`orderedGates`), and the move of a small cap by the gate chart (`capMove`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N36_1Fin

/-- **36.1.** -/
theorem n36_1 : IGBlueprint.Lib.Stm.n36_1 :=
  n36_1_from (fun _ => smallCaps) (fun _ => orderedGates) (fun _ => capMove)

end IGBlueprint.Lib.N36_1Fin
