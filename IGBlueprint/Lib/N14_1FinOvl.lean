import IGBlueprint.Lib.N14_1FinOvlCmp
import IGBlueprint.Lib.N14_1FinOvlSup
import IGBlueprint.Lib.N14_1FinOvlTst
import IGBlueprint.Lib.N14_1FinOvlPrf

/-!
# Node 14.1, uniqueness: the overlap

`overlap`: for two left curves with the same standard ends the conditional laws of the right curve, restricted to the right test and
read by a measurable map, are not mutually singular.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

/-- **The overlap.** -/
theorem overlap {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) : Overlap k w :=
  overlap_of_steps cmp near tst prof reg sep hk hw

end IGBlueprint.Lib.N14_1FinOvl
