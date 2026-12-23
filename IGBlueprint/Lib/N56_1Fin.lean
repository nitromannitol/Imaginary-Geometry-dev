import IGBlueprint.S56CircleData
import IGBlueprint.Lib.N56_1FinAsm
import IGBlueprint.Lib.N56_1FinCol
import IGBlueprint.Lib.N56_1FinBnd
import IGBlueprint.Lib.N56_1FinPln
import IGBlueprint.Lib.N56_1FinDet
import IGBlueprint.Lib.N56_1FinGap
import IGBlueprint.Lib.N56_1FinRst
import IGBlueprint.Lib.N56_1FinMir
import IGBlueprint.Lib.N46_3FinDefs

/-!
# Node 56.1: high-variance original-circle spectrum

The only open input is the **first clause of 46.3** (`Inw`: the projected strip path is an inward traversal which marks the plane ray).
46.1, the second clause of 46.3, 53.4 and 55.1 are not hypotheses.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 56.1** from the first clause of 46.3. -/
theorem n56_1_of (h46 : ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p)) :
    Shared56_1 :=
  n56_1_of_steps bandStep colStep planeStep inStep gapStep startStep backStep mirStep h46

/-- Node 56.1 from 46.3 in the wording of the shared repository. -/
theorem n56_1_of_n46_3 (h46 : N46_3Fin.Stm46_3) : Shared56_1 :=
  n56_1_of fun K p hK hp => (h46 K p hK hp).1

end IGBlueprint.Lib.N56_1Fin
