import IGBlueprint.Lib.Stm63_2
import IGBlueprint.Lib.N63_2FinGap
import IGBlueprint.Lib.N63_2FinRul
import IGBlueprint.Lib.N63_2FinWal

/-!
# Node 63.2: real jumps at new genuine records

No open input is used. The walls of a clean pocket are shores of the outer chart (`wallStep`), a grounded record at a shore is a signed
contact with the native gap (`sideStep`), and contacts of height zero are matched (`ruleStep`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N63_2Fin

/-- **Node 63.2.** -/
theorem n63_2 : IGBlueprint.Lib.Stm.n63_2 := n63_2_of_steps rayStep wallStep sideStep ruleStep

end IGBlueprint.Lib.N63_2Fin
