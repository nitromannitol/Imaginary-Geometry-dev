import IGBlueprint.Lib.N7_4Final
import IGBlueprint.Lib.N7_4FinBU

/-!
# Node 7.4 without hypotheses
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N7_4Proof

/-- **Node 7.4.** -/
theorem n7_4 : type_of% @IGBlueprint.n7_4 := N7_4Final.n7_4_of fun k hk s => N7_4Fin.hasPair k hk s

end IGBlueprint.Lib.N7_4Proof
