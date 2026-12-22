import IGBlueprint.Lib.N35_3FinStpMain
import IGBlueprint.Lib.N35_3FinStoTop
import IGBlueprint.Lib.N35_3FinRebTop

/-!
# Node 35.3: the short step and the cap piece

* `step35`: from a fixed time at which the branch to `u` has passed, the branch to `u` follows the branch to `v` as long
  as only a small cap at the tip is removed.
* `capFollow35`: the same from any later cut, for a cap of any radius which leaves the second target outside.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N35_3

/-- **The short step.** -/
theorem step35 : Step35 := step35_of stop35 rebaseLift35

/-- **The cap piece.** -/
theorem capFollow35 : CapFollow35 := fun K w hK hw v u hv hu hne hiv hiu q ρ hρ hρ1 =>
  capFollow35_of cutOrder35 step35 K w hK hw v u hv hu hne hiv hiu q ρ hρ hρ1

end IGBlueprint.Lib.N35_3
