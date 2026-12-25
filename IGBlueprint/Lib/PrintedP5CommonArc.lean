import IGBlueprint.Lib.PrintedP5Jump
import IGBlueprint.Lib.PrintedP5S6aClaim

/-!
# IG IV, Theorem 1.7: the planar statement behind the jump

`CommonArc k` is the named hypothesis of the files on the jump between two samples. It is the theorem `p5_S6a`.
-/

set_option autoImplicit false

namespace IGBlueprint.PrintedP5

/-- Two canonical rays which run through one arc differ near an inner point of the arc by one multiple of the period. -/
theorem commonArc {k : ℝ} (hk : 0 < k) (hk4 : k < 4) : CommonArc k :=
  p5_S6a k hk hk4

end IGBlueprint.PrintedP5
