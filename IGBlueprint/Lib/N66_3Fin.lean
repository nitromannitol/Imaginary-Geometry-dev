import IGBlueprint.Lib.N66_3FinFst
import IGBlueprint.Lib.N66_3FinCel
import IGBlueprint.Lib.N66_3FinPie

/-!
# Node 66.3: proper-domain radial duality below eight

`n66_3_of`: 66.3 in the wording of the shared main (`N50_1Fin.Open66_3`) from 35.3, 47.2, the used part of 50.2, 63.7, 65.1, 65.3 and 66.1.
`n66_3_of_read`: the same with 66.1 replaced by its remaining step `N66_1Fin.ReadStep`. The word (d;d) alone, as 50.1 uses it, follows by
`N50_1Fin.used_of`.
The frozen text of 66.3 is false (`Lib/DefectA04Banks.lean`); it is not used here.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib

/-- **66.3.** -/
theorem n66_3_of (h35 : N51_1Fin.Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (h651 : N65_1Fin.Strong)
    (h653 : N65_3Fin.Statement) (h661 : N66_1Fin.Statement) : N50_1Fin.Open66_3 :=
  open66_3_of fibreStep cellStep pieceStep h35 h47 h50 h63 h651 h653 h661

/-- **66.3** from the remaining step of 66.1. -/
theorem n66_3_of_read (h35 : N51_1Fin.Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (h651 : N65_1Fin.Strong)
    (h653 : N65_3Fin.Statement) (hR : N66_1Fin.ReadStep) : N50_1Fin.Open66_3 :=
  n66_3_of h35 h47 h50 h63 h651 h653 (N66_1Fin.of_read hR h35 h47 h50 h63 h651 h653)

end IGBlueprint.Lib.N66_3Fin
