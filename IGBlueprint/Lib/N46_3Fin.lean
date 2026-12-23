import IGBlueprint.Lib.N46_3FinAsm
import IGBlueprint.Lib.N46_3FinGeo
import IGBlueprint.Lib.N46_3FinSpm
import IGBlueprint.Lib.N46_3FinPak
import IGBlueprint.Lib.N46_3FinEnd
import IGBlueprint.Lib.N46_3FinRng
import IGBlueprint.Lib.N44_2Fin

/-!
# Node 46.3: whole-plane counterflow in the occupied strip

`n46_3_of`: the node in the wording of the shared repository, from 34.2, 42.4, the clause `Split` of 46.2, 44.3, and the two steps `GoodStep` and
`ReadStep`, which are not proved here. `n46_3_of_inputs`: the same with the repaired 25.6 and 35.3 in the place of 44.3.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Split)
open IGBlueprint.Lib.N34_5Fin (Open34_2)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N36_2Fin (Open35_3)

/-- **Node 46.3**, from its inputs and the two open steps. -/
theorem n46_3_of (h34 : Open34_2) (h42 : N42_4Fin.Stm42_4) (h44 : N44_3Fin.Statement) (hs : Split) (hg : GoodStep) (hr : ReadStep) : Stm46_3 :=
  n46_3_of_steps h34 h42 hs (geoStep_of h44) (measStep_of (geoStep_of h44)) hg hr packStep endStep rangeStep

/-- **Node 46.3**, with 25.6 and 35.3 in the place of 44.3. -/
theorem n46_3_of_inputs (h25 : R25.Repaired25_6) (h35 : Open35_3) (h34 : Open34_2) (h42 : N42_4Fin.Stm42_4) (hs : Split) (hg : GoodStep)
    (hr : ReadStep) : Stm46_3 :=
  n46_3_of h34 h42 (N44_3Fin.n44_3_of h25 (N44_2Fin.n44_2_of h25 h35)) hs hg hr

end IGBlueprint.Lib.N46_3Fin
