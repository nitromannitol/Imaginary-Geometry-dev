import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.Lib.N72_5FinTpl
import IGBlueprint.Lib.N72_5FinNul
import IGBlueprint.Lib.N72_5FinWlk
import IGBlueprint.Lib.N72_5FinLap
import IGBlueprint.Lib.N72_5FinTas
import IGBlueprint.Lib.N72_5FinMrr
import IGBlueprint.Lib.N72_2Fin
import IGBlueprint.Lib.N72_3FinEnd

/-!
# Node 72.5, corrected text (`Stm72_5`): geometry and restart on the old conical lap

All steps are proved. The hypotheses are 72.3 (only the existence of a collision record is used) and 42.2.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **72.5** from 72.3 and 42.2. -/
theorem n72_5_of (h3 : N72_3Fin.Statement) (h42 : N47_2Fin.Open42_2) : Statement :=
  have h := N72_2Fin.legal_of_42 h42
  statement_of_steps h3 tipStep (nullStep h) (walkStep h) mirrorStep lapStep tailStep

/-- **72.5** from the inputs of 72.3. -/
theorem n72_5_of_inputs (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : Statement :=
  n72_5_of (N72_3Fin.n72_3_of hs h2 h3 h4 h25 h35 h42 h46) h42

end IGBlueprint.Lib.N72_5Fin
