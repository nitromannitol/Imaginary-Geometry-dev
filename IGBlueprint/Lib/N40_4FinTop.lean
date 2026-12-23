import IGBlueprint.Lib.N40_4FinWrd
import IGBlueprint.Lib.N40_4FinCts
import IGBlueprint.Lib.N40_4FinVis
import IGBlueprint.Lib.N40_4FinEqu
import IGBlueprint.Lib.N40_4FinEnt
import IGBlueprint.Lib.N40_4FinSwd
import IGBlueprint.Lib.N40_3FinPerAll

/-!
# Node 40.4 from its two last steps

All steps but `HoldStep` and `ReadStep` are proved, with node 40.3 (`N40_3Fin.n40_3_rep`) in place of its hypothesis.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N40_4Fin

/-- Node 40.4 in the shared wording, from the step for the switched path in a gap. -/
theorem n40_4_of_follow (h : FollowStep) : Stm40_4 :=
  n40_4_of_steps wordStep shapeStep (visitStep N40_3Fin.n40_3_rep) fieldStep (entryStep N40_3Fin.n40_3_rep) h

/-- Node 40.4 in the shared wording, from its two last steps. -/
theorem n40_4_of_two (h1 : HoldStep) (h2 : ReadStep) : Stm40_4 := n40_4_of_follow (followStep_of h1 h2)

end IGBlueprint.Lib.N40_4Fin
