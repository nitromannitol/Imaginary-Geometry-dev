import IGBlueprint.Lib.N50_2FinStl
import IGBlueprint.Lib.N50_2FinLkm
import IGBlueprint.Lib.N50_2FinGbw
import IGBlueprint.Lib.N50_2FinNas
import IGBlueprint.Lib.N50_2FinInn
import IGBlueprint.Lib.N50_2FinUma

/-!
# Node 50.2: the first clause

`lawStep`: the joint law of the fields in the band. `used50_2_of`: the first clause of 50.2 from 34.2, 34.3, 34.4 and 35.3.
-/

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint

/-- **The joint law of the fields in the band.** -/
theorem lawStep : LawStep := lawStep_of_four laterStep innerStep innStep lenStep

/-- **The first clause of 50.2.** -/
theorem used50_2_of (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h353 : N36_2Fin.Open35_3) : N57_2Fin.Used50_2 :=
  used50_2_law lawStep h2 h3 h4 h353

end IGBlueprint.Lib.N50_2Fin
