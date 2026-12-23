import IGBlueprint.Lib.N44_3FinAsm
import IGBlueprint.Lib.N44_3FinJor
import IGBlueprint.Lib.N44_3FinBnd
import IGBlueprint.Lib.N43_4Fin
import IGBlueprint.Lib.N27_6Fin

/-!
# Node 44.3: the closed past in the complementary band

`n44_3_of`: 44.3 (`Statement`), from 44.2 and 25.6
(`N43_2Fin.R25.Repaired25_6`), which enters through 43.3 and 43.4. `n44_3_of_inputs`: the same with 43.3 and
43.4 as hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N44_3Fin

open IGBlueprint
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

/-- All steps are proved. -/
theorem steps : All := ⟨bandStep, crossStep, diskStep⟩

theorem n44_3_of_inputs (h43 : N43_3Fin.Statement N43_3Fin.flip) (h44 : N43_4Fin.Statement) (h2 : N44_2Fin.Statement) : Statement :=
  of_steps steps h43 h44 h2

/-- **Node 44.3**, from 44.2 and 25.6. -/
theorem n44_3_of (h25 : R25.Repaired25_6) (h2 : N44_2Fin.Statement) : Statement :=
  n44_3_of_inputs (N43_3Fin.n43_3_of h25 N27_6Fin.n27_6) N43_4Fin.n43_4 h2

end IGBlueprint.Lib.N44_3Fin
