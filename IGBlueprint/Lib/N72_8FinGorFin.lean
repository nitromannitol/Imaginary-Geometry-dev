import IGBlueprint.Lib.N72_8FinHit
import IGBlueprint.Lib.N72_8FinGorLk
import IGBlueprint.Lib.N72_8FinGorTw
import IGBlueprint.Lib.N72_8FinGor

/-!
# Node 72.8: `GoReal`

The assembly of the three pieces `hitStep`, `lookStep`, `twinStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_8Fin

/-- **Two banks which are seen at a real point go on together.** -/
theorem goReal : GoReal := goReal_of hitStep lookStep twinStep

end IGBlueprint.Lib.N72_8Fin
