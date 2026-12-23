import IGBlueprint.Lib.N30_4FinOwG
import IGBlueprint.Lib.N30_4FinOwP

/-!
# Node 30.4: the step `OwnGraph`

`ownGraph`: the ray after its own stopping time is the cap graph of every field which agrees with the given one modulo the period
and has the heights of the bank interval. The plane law statement `planeCont` is in `N30_4FinOwG.lean`, the samples in the plane and
in proper windows are in `N30_4FinOwP.lean`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

/-- **`OwnGraph`.** -/
theorem ownGraph {n : ℕ} (d : Survey n) : OwnGraph d := ownGraph_of (N30_4FinOwG.planeCont d.p)

end IGBlueprint.Lib.N30_4Fin
