import IGBlueprint.Lib.N78_MwdLen
import IGBlueprint.Lib.N78_MxiTop
import IGBlueprint.Lib.N78_MxjTop

/-!
# Node 78.1: `TwinStep`, without hypotheses

The three plane steps are proved: `N78_Mxi.pastStep`, `N78_Mwd.lensStep`, `N78_Mxj.crossStep`. **`twinStep`** is their join.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mwd

/-- **`TwinStep`.** The trial does not see the pieces of the moving path before the last chamber. -/
theorem twinStep : N78_Muf.TwinStep := twinStep_of N78_Mxi.pastStep lensStep N78_Mxj.crossStep

end IGBlueprint.Lib.N78_Mwd
