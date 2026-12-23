import IGBlueprint.Lib.N30_4FinOwHAsm
import IGBlueprint.Lib.N30_4FinOwHBank

/-!
# Node 30.4: `OwnReads` from the mean at an own stop

`RandBank`, `TipRead` and `TipMean` are proved, so `OwnMean` is the only step left.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

/-- **`OwnReads` from the conditional mean at an own stop.** -/
theorem ownReads_of_mean {n : ℕ} {d : Survey n} (h : OwnMean d) : OwnReads d := ownReads_of randBank h

end IGBlueprint.Lib.N30_4Fin
