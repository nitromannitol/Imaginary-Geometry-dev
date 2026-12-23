import IGBlueprint.Lib.Stm31_2
import IGBlueprint.Lib.N31_2Fin
import IGBlueprint.Lib.N31_1Fin
import IGBlueprint.Lib.N30_5Fin

/-!
# Node 31.2 from the step `OwnGraph` of node 30.4
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N31_2Fin
open IGBlueprint

/-- **Node 31.2 from `OwnGraph`.** -/
theorem n31_2_of_graph (hG : ∀ {n : ℕ} (d : Survey n), N30_4Fin.OwnGraph d) : IGBlueprint.Lib.Stm.n31_2 :=
  n31_2_of N31_1Fin.n31_1 (N30_5Fin.n30_5_of hG)

/-- **Node 31.2.** -/
theorem n31_2 : IGBlueprint.Lib.Stm.n31_2 := n31_2_of N31_1Fin.n31_1 N30_5Fin.n30_5

end IGBlueprint.Lib.N31_2Fin
