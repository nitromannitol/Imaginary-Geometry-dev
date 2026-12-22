import IGBlueprint.Lib.Stm29_9
import IGBlueprint.Lib.N29_9Fin
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 29.9 without hypotheses

`n29_9`: the frozen statement of node 29.9, with the proof of node 28.2 put in.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N29_9Fin

/-- **Three source angles.** -/
theorem n29_9 : IGBlueprint.Lib.Stm.n29_9 := @n29_9_of @N28_2Proof.n28_2

end IGBlueprint.Lib.N29_9Fin
