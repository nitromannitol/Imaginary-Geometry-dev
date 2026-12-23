import IGBlueprint.Lib.N81_2FinGmk
import IGBlueprint.Lib.N81_1FinTop

/-!
# Node 81.1 without `GrownMark` and `GrowthAnalytic`

`n81_1_of_rest`: `n81_1_of_open` with `GrownMark` and `GrowthAnalytic` put in. What remains: `T781u` (78.1) and the texts of 79.1, 80.1, 80.4, 80.5.
`n81_1_of_end`, `n81_2_of_end`: both nodes from the same five hypotheses, with `ExperimentsEndWell` for 78.1.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N81_1Fin

open IGBlueprint

/-- **Node 81.1** from `T781u` (78.1) and the nodes 79.1, 80.1, 80.4, 80.5. -/
theorem n81_1_of_rest (h781 : Root811.T781u) (h791 : SelSupplier3.T791) (h801 : SelSupplier3.T801)
    (h804 : Root812I.T804) (h805 : Root812I.T805M) : Stm81_1 :=
  n81_1_of_open h781 h791 h801 h804 h805 N81_2Fin.grownMark QMeas.growthAnalytic

/-- **Node 81.1** from `ExperimentsEndWell` (78.1) and the nodes 79.1, 80.1, 80.4, 80.5. -/
theorem n81_1_of_end (h781 : Root812.ExperimentsEndWell) (h791 : SelSupplier3.T791) (h801 : SelSupplier3.T801)
    (h804 : Root812I.T804) (h805 : Root812I.T805M) : Stm81_1 :=
  n81_1_of_rest (experiments_of h781) h791 h801 h804 h805

/-- **Node 81.2** from the same hypotheses: 81.1 is put in. -/
theorem n81_2_of_end (h781 : Root812.ExperimentsEndWell) (h791 : SelSupplier3.T791) (h801 : SelSupplier3.T801)
    (h804 : Root812I.T804) (h805 : Root812I.T805M) : N81_2Fin.Stm81_2 :=
  N81_2Fin.n81_2_of_rest h781 h791 h801 h804 h805 (n81_1_of_end h781 h791 h801 h804 h805)

end IGBlueprint.Lib.N81_1Fin

#print axioms IGBlueprint.Lib.N81_1Fin.n81_1_of_rest
#print axioms IGBlueprint.Lib.N81_1Fin.n81_1_of_end
#print axioms IGBlueprint.Lib.N81_1Fin.n81_2_of_end
