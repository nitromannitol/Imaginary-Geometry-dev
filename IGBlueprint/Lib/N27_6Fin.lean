import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N27_6FinFbI
import IGBlueprint.Lib.N27_6FinFla
import IGBlueprint.Lib.N27_6FinPoc
import IGBlueprint.Lib.N27_6FinTer
import IGBlueprint.Lib.N27_6FinPla
import IGBlueprint.Lib.N27_6FinWsd
import IGBlueprint.Lib.N27_6FinBnd

/-!
# Node 27.6: First original wall landing

The assembly, without hypotheses.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N27_6Fin

/-- The field in the pocket at the landing. -/
theorem finalField : FinalField := finalField_of fibres planes flank wallSide bounded

/-- **Node 27.6.** -/
theorem n27_6 : IGBlueprint.Lib.Stm.n27_6 := n27_6_from geometry overshoot finalField localGraph

end IGBlueprint.Lib.N27_6Fin
