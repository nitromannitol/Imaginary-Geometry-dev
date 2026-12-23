import IGBlueprint.Lib.N78_MvmAsm
import IGBlueprint.Lib.N78_MvpFin

/-!
# Node 78.1, `MergeTieStep` from the three open parts

`PathSidesStep` is put in.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mvm

/-- **`MergeTieStep`** from `OnceStep`, `TipStep` and `CornerStep`. -/
theorem mergeTieStep_three (hO : OnceStep) (hT : TipStep) (hC : CornerStep) : N78_Mva.MergeTieStep :=
  mergeTieStep_of hO hT hC N78_Mvp.pathSidesStep

end IGBlueprint.Lib.N78_Mvm
