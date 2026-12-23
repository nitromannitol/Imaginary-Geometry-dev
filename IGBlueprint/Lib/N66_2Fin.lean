import IGBlueprint.Lib.N66_2FinMir
import IGBlueprint.Lib.N66_2FinGrw
import IGBlueprint.Lib.N66_2FinRad

/-!
# Node 66.2: no carried mark is read in the open raw interval

From 64.8. A mark of the word is a force of the global driver. If the inclusion of a traversal took a real
point strictly between the edges to such a force at a time `t > 0`, the backward chordal flow from this point and the backward radial flow
from the force would stay together until the point reaches the local driver, and there the force would be at the global driver together with a
whole interval of points which keep a positive distance.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N66_2Fin

/-- **66.2 from 64.8.** -/
theorem n66_2_of : N64_8Fin.Statement → Statement := statement_of_steps coreStep growStep radStep

end IGBlueprint.Lib.N66_2Fin
