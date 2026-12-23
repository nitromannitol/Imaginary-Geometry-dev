import IGBlueprint.Lib.N72_9FinHitGnd
import IGBlueprint.Lib.N46_1Final

/-!
# Node 72.9: `HitStep`

**`hitStep`**, without a hypothesis. The input 46.1 is taken from its proof in the library (`N46_1.n46_1_of_nodes`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib

theorem used46 : type_of% @IGBlueprint.n46_1 := fun K p hK hp =>
  N46_1.n46_1_of_nodes K p hK hp @n19_2 @n29_12 @n27_3 @n27_5 @n43_2 @n43_4 @n44_3 @n40_4

/-- **The second step of 72.9.** -/
theorem hitStep : N72_9Fin.HitStep := hitStep_of_46 used46

end IGBlueprint.Lib.N72_9FinHit
