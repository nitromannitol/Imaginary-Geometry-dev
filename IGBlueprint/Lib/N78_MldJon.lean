import IGBlueprint.Lib.N78_MldBeg
import IGBlueprint.Lib.N78_MldLve
import IGBlueprint.Lib.N78_MirTop

/-!
# Node 78.1: `BeginStep` from `RealStep` and the two statements about nearby lines

`ShapeStep`, `InnerStep` and `LeaveStep` are proved and are put in here.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint.Lib.N78_Mom

theorem beginStep_of_catch (hR : RealStep) (h1 : CatchLineStep) (h2 : CatchContStep) : BeginStep :=
  beginStep_of N78_Msh.shapeStep N78_Mir.innerStep hR h1 h2 leaveStep

end IGBlueprint.Lib.N78_Mld
