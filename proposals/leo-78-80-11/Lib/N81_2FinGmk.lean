import IGBlueprint.Lib.N81_2FinGmkF
import IGBlueprint.Lib.N81_2Fin
import IGBlueprint.Lib.N80_5FinGan
import IGBlueprint.Lib.N77_2FinEnd
import IGBlueprint.Lib.N78_XoneTop

/-!
# Node 81.2 without `GrownMark` and `GrowthAnalytic`

`grownMark`: the statement `QMeas.GrownMark` of 81.2, proved by the other group. `n81_2_of_rest`: `n81_2_of_nodes` with 77.2, `XoneStep`, `GrownMark` and
`GrowthAnalytic` put in. What remains: `ExperimentsEndWell` (78.1) and the texts of 79.1, 80.1, 80.4, 80.5, 81.1.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N81_2Fin

open IGBlueprint

/-- **`GrownMark`**: the grown cut keeps the force mark. -/
theorem grownMark : QMeas.GrownMark := GrownStub.grownMark

/-- **Node 81.2** from `ExperimentsEndWell` (78.1) and the nodes 79.1, 80.1, 80.4, 80.5, 81.1. -/
theorem n81_2_of_rest (h781 : Root812.ExperimentsEndWell) (h791 : SelSupplier3.T791) (h801 : SelSupplier3.T801)
    (h804 : Root812I.T804) (h805 : Root812I.T805M) (h811 : Root812.T81_1) : Stm81_2 :=
  n81_2_of_nodes h781 N77_2Fin.corrected h791 h801 h804 h805 h811 N78_XoneFin.xoneStep grownMark QMeas.growthAnalytic

end IGBlueprint.Lib.N81_2Fin

#print axioms IGBlueprint.Lib.N81_2Fin.grownMark
#print axioms IGBlueprint.Lib.N81_2Fin.n81_2_of_rest
