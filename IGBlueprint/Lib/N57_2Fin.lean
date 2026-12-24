import IGBlueprint.Lib.N57_2FinRys
import IGBlueprint.Lib.N57_2FinPrd
import IGBlueprint.Lib.N57_2FinPrj
import IGBlueprint.Lib.N57_2FinInD
import IGBlueprint.Lib.N57_2FinFus

/-!
# Node 57.2: banks and components from a common root

`n57_2_of`: the 57.2 (`Statement`: with `earlyBanks` in place of `lowerProper`), from 35.3 and the first clause of 50.2. Our frozen
text of 57.2 is false (`Lib/DefectA04Banks.lean`, `n57_2_false`). 34.4, 47.2, 49.2, 51.1, 51.4 and 57.1 are not inputs.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N57_2Fin

/-- The step for the banks of a rooted path. -/
theorem earlyStep : EarlyStep := earlyStep_of measStep prodStep rayStep

/-- **57.2**, from 35.3 and the first clause of 50.2. -/
theorem n57_2_of (h35 : Open35_3) (h50 : Used50_2) : Statement := statement_of earlyStep projStep inRootStep fuseStep h35 h50

end IGBlueprint.Lib.N57_2Fin
