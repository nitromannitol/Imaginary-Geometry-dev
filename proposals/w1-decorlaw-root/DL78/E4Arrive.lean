import DL78.E4Orient
import DL78.E4Good1
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_7FinWall
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N78_RcvArr

/-!
The local chart at the point where path `j` meets line `j`, on `Base`: the lens of the auxiliary, near the real point where
the auxiliary lands. With `E4Orient.wrong_dir` it fixes the direction of the line at the circle of the disk chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.E3
open IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-! ### Clocks -/










/-! ### The lens avoids both paths -/






/-! ### Arrival and the join -/



/-! ### The lifted lens -/



/-! ### The local chart and the direction -/


end IGBlueprint.E3
