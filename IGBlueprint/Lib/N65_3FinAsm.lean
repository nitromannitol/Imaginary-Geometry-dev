import IGBlueprint.Lib.N65_3FinGrd
import IGBlueprint.Lib.N65_3FinFot
import IGBlueprint.Lib.N65_3FinLef
import IGBlueprint.Lib.N65_3FinFit
import IGBlueprint.Lib.N65_3FinJoi
import IGBlueprint.Lib.N65_3FinRoo
import IGBlueprint.Lib.N65_3FinTac
import IGBlueprint.Lib.N61_2Fin
import IGBlueprint.Lib.N57_2Fin
import IGBlueprint.Lib.N64_4Fin
import IGBlueprint.Lib.N64_5Fin

/-!
# Node 65.3: the statement from the two crossings

What is not proved here: `FootStep` (a held stage comes to the joint, `N65_3FinFot`; it gives `ArriveStep`, as `GroundStep` of `N65_3FinGrd` also
does) and `BirthStep` (a held stage runs through the new birth lift `rPlus`, `N65_3FinLef`; it gives `CrossStep .left`). All other steps are proved. The inputs are 35.3, 47.2, the first clause of 50.2 and 63.7,.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **65.3 from the two crossings.** -/
theorem statement_of_crossings (hA : ArriveStep) (hL : CrossStep .left) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : Statement := by
  have h57 := N57_2Fin.n57_2_of h35 h50
  exact statement_of interiorStep tailStep (fun e => by cases e; exacts [hL, crossRight_of h47 hA]) joinStep rootStep fitStep h35 h47
    (N61_2Fin.n61_2_of h35) h57 (N64_5Fin.n64_5_of h35 h47 h57 (N64_4Fin.n64_4_of h35 h57 h63))

/-- **65.3 from the two open steps.** -/
theorem statement_of_steps (hG : GroundStep) (hB : BirthStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : Statement :=
  statement_of_crossings (arriveStep_of hG) (crossLeft_of hB) h35 h47 h50 h63

/-- **65.3 from the two held stages.** -/
theorem statement_of_stages (hF : FootStep) (hB : BirthStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : Statement :=
  statement_of_crossings (arriveStep_of_foot hF) (crossLeft_of hB) h35 h47 h50 h63

end IGBlueprint.Lib.N65_3Fin
