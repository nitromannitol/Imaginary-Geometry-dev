import IGBlueprint.Lib.N63_6FinAsm
import IGBlueprint.Lib.N63_6FinItr
import IGBlueprint.Lib.N63_6FinMks
import IGBlueprint.Lib.N63_6FinOut
import IGBlueprint.Lib.N62_5Fin

/-!
# Node 63.6: stability under an avoided end change

`n63_6 : Goal`, the text of 63.6 (`flip` for the mirrored field, `jointGraph` for the graph), without
hypotheses. `n63_6_of`: the same from the statement of 62.5. The steps: `stemStep`, `matchStep`, `markStep`, `interStep`, `stopStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N63_6Fin

/-- **Node 63.6** from 62.5. -/
theorem n63_6_of (h62 : N62_7Fin.Open62_5) : Goal := goal_of h62 stemStep matchStep markStep (interStep markStep) stopStep

/-- **Node 63.6.** -/
theorem n63_6 : Goal := n63_6_of N62_5Fin.n62_5

end IGBlueprint.Lib.N63_6Fin
