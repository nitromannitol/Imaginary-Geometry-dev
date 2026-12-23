import IGBlueprint.Lib.N49_4FinCho
import IGBlueprint.Lib.N49_4FinOne

/-!
# Node 49.4, "Filling disks swallowed by a finite chord"

`n49_4_of`: 49.4 (`Statement`), from 35.3 and 51.3 in the same wording. `n49_4_of_tour`: of 51.3 only
the existence of a filling which tours the boundary is used, for the words of 49.4.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N49_4Fin

/-- **49.4** from 35.3 and the existence in 51.3. -/
theorem n49_4_of_tour (h35 : Open35_3) (h51 : Tour) : Statement := statement_of lists targetStep chordStep oneStep h35 h51

/-- **49.4** from 35.3 and 51.3. -/
theorem n49_4_of (h35 : Open35_3) (h51 : IGBlueprint.Lib.N51_3Fin.Statement) : Statement := n49_4_of_tour h35 (tour_of h51)

end IGBlueprint.Lib.N49_4Fin
