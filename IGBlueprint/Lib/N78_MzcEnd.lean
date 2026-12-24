import IGBlueprint.Lib.N78_MzcHld
import IGBlueprint.Lib.N78_MzlTop
import IGBlueprint.Lib.N78_Mzm

/-!
# Node 78.1, `cx_mass`: `N78_Mzd.EdgeWordStepC joined`

The three parts are proved: `N78_Mzm.readPart`, `N78_Mzl.movingPart`, `N78_Mzc.heldPart`. So the height of the terminal word on the edge of the last chamber is known, without a hypothesis.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mzc

/-- **The heights of the terminal word on the edge.** -/
theorem edgeWord : N78_Mzd.EdgeWordStepC N78_Myz.joined := edgeWord_of (N78_Mzm.readPart _) N78_Mzl.movingPart (heldPart _)

end IGBlueprint.Lib.N78_Mzc
