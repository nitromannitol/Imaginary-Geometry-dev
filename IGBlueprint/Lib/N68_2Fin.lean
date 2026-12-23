import IGBlueprint.Lib.N68_2FinStp
import IGBlueprint.Lib.N68_2FinArc
import IGBlueprint.Lib.N68_2FinPol

/-!
# Node 68.2: a regular flank on each stopped component

`n68_2_of`: the statement, from 35.3, the conclusion `Open67_1` of 67.1, the parts `Used66_3` and `BankMatch` of 66.3,
and the step `RideStep` of 65.4. 64.5, 64.7, 65.1 and the full 66.3 are not used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **68.2.** -/
theorem n68_2_of (h66 : N56_9Fin.Used66_3) (hB : N67_1Fin.BankMatch) (hR : N65_4Fin.RideStep) (h67 : N56_9Fin.Open67_1) (h35 : Open35_3) : Statement :=
  statement_of arcStep poleStep flankStep h66 hB hR h67 h35

end IGBlueprint.Lib.N68_2Fin
