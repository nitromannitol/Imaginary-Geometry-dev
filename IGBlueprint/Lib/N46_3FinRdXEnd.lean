import IGBlueprint.Lib.N46_3Fin
import IGBlueprint.Lib.N46_3FinGdXAll
import IGBlueprint.Lib.N46_3FinRdXAll

/-!
# Node 46.3 from its input nodes

`goodStep_of` and `readStep_of` put into the assembly `n46_3_of`: no step of the node is left as a hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Split)
open IGBlueprint.Lib.N34_5Fin (Open34_2)

/-- **Node 46.3** from 34.2, 42.4, 44.3, 46.1 and the hypothesis `Split` of 46.2. -/
theorem n46_3_of_nodes (h34 : Open34_2) (h42 : N42_4Fin.Stm42_4) (h44 : N44_3Fin.Statement) (hs : Split) (h46 : Open46_1) : Stm46_3 :=
  n46_3_of h34 h42 h44 hs (goodStep_of h46) (readStep_of h46 h44)

end IGBlueprint.Lib.N46_3Fin
