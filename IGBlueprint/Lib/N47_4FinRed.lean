import IGBlueprint.Lib.N47_4FinTop
import IGBlueprint.Lib.N47_4FinLawAsm
import IGBlueprint.Lib.N47_3Fin

/-!
# Node 47.4: the assembly with node 47.3 inserted

`statement_red`: the statement from the remaining steps, 35.3 and 42.2. The corrected 47.3 and its step `ContStep` are the theorems of `N47_3Fin`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **The statement from the remaining steps**, with 35.3 and 42.2 as the only inputs. -/
theorem statement_red (hL : LimitStep) (hC : LiftStep) (hF : ChartStep) (hM : MeetStep) (hI : InStep) (hD : DenseStep) (hH : HeadStep)
    (hS : StopStep) (h1 : FieldStep) (h2 : DrawStep) (h35 : Open35_3) (h42 : Open42_2) : Statement :=
  statement_of ⟨hL, hC, hF, hM, hI, hD, hH, hS, N47_3Fin.contStep, lawStep_of h1 h2⟩ h35 h42 (N47_3Fin.statement h35 h42)

end IGBlueprint.Lib.N47_4Fin
