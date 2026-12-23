import IGBlueprint.Lib.N67_1FinAsm
import IGBlueprint.Lib.N65_4FinSts

/-!
# Node 67.1: matching stops selected on the two opening sheets

`n67_1_of`: the statement (`N56_9Fin.Open67_1`) from exact statements of open inputs: 35.3, 47.2, the part of 50.2 which is used in 57.2, 63.7, the repaired
25.6 and two steps on one bank from the proof of 65.4 (`N65_4Fin.RideStep`, `N67_1Fin.LapRule'`). The step `N65_4Fin.StemStep` follows from `RideStep`
(`N65_4Fin.stemStep_of`). The full 66.3 and 65.1 are not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **67.1**, from its open inputs. -/
theorem n67_1_of (h35 : N36_2Fin.Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (h25 : N43_2Fin.R25.Repaired25_6)
    (hR : N65_4Fin.RideStep) (hL : LapRule') : N56_9Fin.Open67_1 :=
  have hi : N66_3Fin.Inp := ⟨h35, h47, h50, h63⟩
  main hi (N65_4Fin.stemStep_of hi hR) hR hL h25

end IGBlueprint.Lib.N67_1Fin
