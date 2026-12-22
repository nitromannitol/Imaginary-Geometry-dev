import IGBlueprint.Lib.Stm31_1
import IGBlueprint.Lib.N31_1FinTop
import IGBlueprint.Lib.N31_1FinN2

/-!
# Node 31.1: finite nets for joining paths

`n31_1`: the frozen statement of node 31.1, without hypotheses. The estimate for separated windows (`windowTrials`) gives the
core estimate, and the other pieces are assembled in `n31_1_wt`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N31_1Fin

/-- **Node 31.1.** -/
theorem n31_1 : IGBlueprint.Lib.Stm.n31_1 := n31_1_wt windowTrials

end IGBlueprint.Lib.N31_1Fin
