import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N51_1Fin
import IGBlueprint.Lib.N51_2Fin

/-!
# Node 51.3: the inputs from 35.3 and 49.2

51.1 follows from 35.3 and 49.2 (`N51_1Fin.n51_1_of`), 51.2 from 35.3 (`N51_2Fin.n51_2_of`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N51_3Fin

theorem open51_2_of (h35 : Open35_3) : Open51_2 := N51_2Fin.n51_2_of h35

theorem inputs_of (h35 : Open35_3) (h49 : Stm49_2) : Inputs :=
  ⟨h35, h49, N51_1Fin.n51_1_of h35 h49, open51_2_of h35⟩

end IGBlueprint.Lib.N51_3Fin
