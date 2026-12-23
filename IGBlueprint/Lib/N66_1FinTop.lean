import IGBlueprint.Lib.N66_1FinAsm
import IGBlueprint.Lib.N66_1FinFib
import IGBlueprint.Lib.N66_1FinLoc
import IGBlueprint.Lib.N66_3FinUsdShp

/-!
# Node 66.1: the inputs, and the reduction to the cells

`inputs_of`: the inputs of the steps from 35.3, 47.2, the first clause of 50.2, 63.7 and 65.4. The part of 64.7 which is used is proved in 66.3
(`N66_3Fin.Inp.core_ae`). `of_cells`: 66.1 from the two steps on the cells. No module which 66.3 imports may import this one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **The inputs of the steps.** -/
theorem inputs_of (hi : N66_3Fin.Inp) (h654 : N65_4Fin.Statement) (ride : N65_4Fin.RideStep) (real : N65_4Fin.RealStep) : Inputs where
  h35 := hi.h35
  h47 := hi.h47
  h57 := hi.h57
  h645 := N64_5Fin.n64_5_of hi.h35 hi.h47 hi.h57 (N64_4Fin.n64_4_of hi.h35 hi.h57 hi.h63)
  h646 := N64_6Fin.n64_6_of hi.h35 hi.h47 hi.h57 hi.h63
  h647 := hi.core_ae
  h654 := h654
  ride := ride
  real := real

/-- **66.1 from the two steps on the cells.** -/
theorem of_cells (hC : CellStep) (hR : ReadStep) (hi : Inputs) : Statement :=
  assemble uniqueStep shapeStep measStep localStep hC hR fibreStep hi

end IGBlueprint.Lib.N66_1Fin
