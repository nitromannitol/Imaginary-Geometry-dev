import IGBlueprint.Lib.Stm43_6
import IGBlueprint.Lib.N43_6FinAsm
import IGBlueprint.Lib.N43_6FinDense
import IGBlueprint.Lib.N43_6FinSee
import IGBlueprint.Lib.N43_6FinCodes
import IGBlueprint.Lib.N43_6FinTrial

/-!
# Node 43.6: density of matching stops

`n43_6`: the frozen statement, without hypotheses. Neither 43.3 nor the second stage of an arm is used: from the dense list there
are first landings in every interval of the matching shore.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N43_6Fin

/-- **Landings of a dense list** in an interval of constant height in the landing window. -/
theorem denseStep : DenseStep := denseStep_of trialStep codesStep seeStep

/-- **Node 43.6.** Matching stops of any dense list are dense on both shores. -/
theorem n43_6 : IGBlueprint.Lib.Stm.n43_6 := n43_6_of_dense denseStep

/-- Node 43.6 in the wording of the other group: `N43_3Fin.flip` is word for word their `flipField`. -/
theorem n43_6_flip : Statement N43_3Fin.flip := statement_of_dense denseStep _

end IGBlueprint.Lib.N43_6Fin
