import IGBlueprint.Lib.RingGrowthCont
import IGBlueprint.Lib.RingGrowthLength
import IGBlueprint.Lib.RingGrowthMap

/-!
# Ring growth

The complement of a growing hull in a simply connected domain is the conformal image of a ring whose modulus is
continuous, strictly decreasing, and tends to `0` when the tip comes to the boundary.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.RingGrowth

theorem ring_growth : Statement := ring_growth_of goalMap goalGrow goalLeft goalRight goalLength goalFill

end IGBlueprint.Lib.RingGrowth
