import IGBlueprint.S25Interior
import IGBlueprint.WallArrival
import IGBlueprint.Lib.N43_3Fin
import IGBlueprint.Lib.N43_4FinSdc
import IGBlueprint.Lib.N43_4FinRay
import IGBlueprint.Lib.N43_4FinPnt

/-!
# Node 43.4: meetings of the full stopped codes

The assembly of the steps. 25.6 and 27.6 enter through 43.3 and through the slit after a wrong landing.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

/-- **Node 43.4.** -/
theorem n43_4 : Statement :=
  have h25 : R25.Repaired25_6 := @IGBlueprint.n25_6
  have h27 : IGBlueprint.Lib.Stm.n27_6 := @IGBlueprint.n27_6
  of_miss rayStep polarStep sameStep oppStep (helpStep h25 h27) (pairStep h25 h27) (shapeStep (N43_3Fin.n43_3_flip))
    (missArm h25 h27) (sideStep h25 h27) (pointStep (N43_3Fin.n43_3_flip))

end IGBlueprint.Lib.N43_4Fin
