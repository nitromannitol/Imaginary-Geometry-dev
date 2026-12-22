import IGBlueprint.Lib.N40_3FinRetWpt
import IGBlueprint.Lib.N40_3FinRetMet

/-!
# Node 40.3 from the two facts about strands

`n40_3_of_strand`: the shared statement of node 40.3 from `RecruitPart` and `PersistPart` alone. The switch at a contact is done by
the dimensions of contact sets (`wallPart`, `meetOld`, `meetNew`); `FreshPart` and `ReturnPart` are not used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N40_3Fin

/-- **Node 40.3** in the shared wording, from helpers after a switch and persistence. -/
theorem n40_3_of_strand (h1 : RecruitPart) (h2 : PersistPart) : Repaired40_3 :=
  n40_3_of_dim h1 h2 wallPart meetOld meetNew

end IGBlueprint.Lib.N40_3Fin
