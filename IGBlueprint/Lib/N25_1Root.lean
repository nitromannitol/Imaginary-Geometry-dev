import IGBlueprint.S22
import IGBlueprint.Lib.N25_1Assembly

/-! Node 22.1 in the exact form taken as a hypothesis by the assembly of node 25.1. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N25_1

theorem n22_1_hyp : N22_1Hyp := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU

end IGBlueprint.Lib.N25_1
