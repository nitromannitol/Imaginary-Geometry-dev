import IGBlueprint.Lib.N68_1FinAsm
import IGBlueprint.Lib.N68_1FinStp
import IGBlueprint.Lib.N68_1FinCel

/-!
# Node 68.1: original records on a witnessing branch

`n68_1_of`: the 68.1 of the shared main (`Statement` in `Lib/N68_1FinDefs.lean`), from the hypotheses

* 35.3 (`N36_2Fin.Open35_3`), 47.2 (`N47_2Fin.Statement`), 63.7 (`N63_7Fin.Goal`),
* the first clause of 50.2 (`N57_2Fin.Used50_2`), 65.1 in the strong form (`N65_1Fin.Strong`), 65.3 (`N65_3Fin.Statement`),
* the repaired 25.6 (`N43_2Fin.R25.Repaired25_6`).

The other inputs of the node are not used as hypotheses: 51.1 not at all; of 64.2 the proved steps; 64.4, 65.2, 65.4, 67.1 and the used part of 66.3 follow from
the list above.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N68_1Fin

/-- **The outer banks.** -/
theorem mainStep (J : Inps) : MainStep := fun _ _ _ _ _ _ _ _ _ _ hK hw hu => gd_ae J hK hw hu

/-- **The cell.** -/
theorem cellStep (J : Inps) : CellStep := fun _ _ _ _ _ _ _ hK hw hu he h0 => cel_ae J hK hw hu he h0

/-- **68.1**, in the wording of the shared main. -/
theorem n68_1_of (h35 : N36_2Fin.Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (h25 : N43_2Fin.R25.Repaired25_6)
    (h651 : N65_1Fin.Strong) (h653 : N65_3Fin.Statement) : Statement :=
  have J : Inps := ⟨h35, h47, h50, h63, h25, h651, h653⟩
  statement_of (mainStep J) (cellStep J) lastStep h35 (N64_5Fin.n64_5_of h35 h47 J.inp.h57 J.inp.h64) J.h652 J.h66 J.inp.bankMatch J.ride J.h67

end IGBlueprint.Lib.N68_1Fin
