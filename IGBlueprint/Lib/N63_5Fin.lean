import IGBlueprint.Lib.N63_5FinAsm
import IGBlueprint.Lib.N63_5FinJnt
import IGBlueprint.Lib.N63_5FinOrd

/-!
# Node 63.5: the correctly marked stop without weights, and its exchange

`n63_5_of`: the node (`Statement` in `N63_5FinDefs`). Hypotheses: the inputs of 50.2 (`N50_2Fin.Inp`: 34.2, 34.3, 34.4, 35.3, 36.2,
48.1, 48.3, 48.4), 50.2, 63.1, 67.1, and the part `Used66_3` of 66.3 which 67.1 uses too. Nothing from 64.7, 66.1, 66.2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 63.5**, from its inputs. -/
theorem n63_5_of (I : N50_2Fin.Inp) (h50_2 : N50_2Fin.Statement) (h63_1 : N63_1Fin.Statement) (h66_3 : N56_9Fin.Used66_3) (h67_1 : N56_9Fin.Open67_1) :
    Statement :=
  statement_of ⟨jntStep, hitStep, ordStep⟩ I h50_2 h63_1 h66_3 h67_1

end IGBlueprint.Lib.N63_5Fin
