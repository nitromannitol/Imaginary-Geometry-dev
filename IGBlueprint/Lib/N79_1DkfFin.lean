import IGBlueprint.Lib.N79_1DkfOpn
import IGBlueprint.Lib.N79_1SndGap
import IGBlueprint.Lib.N79_1FsdRoot
import IGBlueprint.Lib.N79_1FcvHgt

/-!
# Node 79.1: the second line, without hypotheses

`foreGapStep` closes `ForeGapStep`, and with it `fore_edge`. `n79_1_of_rest`: the frozen text of the node from the statements which are not proved in this tree.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Dkf

theorem foreGapStep : N79_1Fof.ForeGapStep := foreGapStep_of_two N79_1Fsd.diskStep N79_1Fcv.heightStep

/-- **`fore_edge`** without hypotheses. -/
theorem foreEdge : type_of% (N79_1FedSnf.fore_edge_of_gap foreGapStep) := N79_1FedSnf.fore_edge_of_gap foreGapStep

/-- **Node 79.1** from the four statements which are not proved in this tree. -/
theorem n79_1_of_rest (hdm : DiscMarkovStep) (hr : RemainderStep) (hf : ∀ b, RemainderFullStep b) (h78 : N78_2) :
    type_of% @(n79_1_of foreGapStep hdm hr hf h78) := n79_1_of foreGapStep hdm hr hf h78

end IGBlueprint.Lib.N79_1Dkf
