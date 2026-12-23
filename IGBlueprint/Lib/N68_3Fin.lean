import IGBlueprint.Lib.N68_3FinAsm

/-!
# Node 68.3: stopped order, projections and reversal below eight

`n68_3_of`: the statement (`Statement`), for the rooted filling `rootFill`. `statement_of` in `Lib/N68_3FinAsm.lean` is the same for any choice of the rooted fillings.

Hypotheses: 35.3; the first clause of 51.3; 64.5; 64.7; the parts `Used66_3` and `BankMatch` of 66.3; the step `N65_4Fin.RideStep` of 65.4; 67.1; the repaired 25.6.
Not used: 49.2, 51.1, 51.2, 56.9, 64.2, 67.2, 68.1, 68.2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **68.3**, stopped order, projections and reversal below eight, from its open inputs. -/
theorem n68_3_of (h35 : N36_2Fin.Open35_3) (h51 : Open51_3 N49_2Fin.rootFillN) (h64 : N64_5Fin.Statement) (h647 : N67_2Fin.Open64_7 N49_2Fin.rootFillN)
    (h66 : N56_9Fin.Used66_3) (hB : N67_1Fin.BankMatch) (hR : N65_4Fin.RideStep) (h67 : N56_9Fin.Open67_1) (h25 : N43_2Fin.R25.Repaired25_6) :
    Statement N49_2Fin.rootFillN :=
  statement_of ⟨h35, h51, h64, h647, h66, hB, hR, h67, h25⟩

end IGBlueprint.Lib.N68_3Fin
