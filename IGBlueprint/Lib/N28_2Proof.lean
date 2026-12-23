import IGBlueprint.Lib.Stm28_2
import IGBlueprint.Lib.N28_2P3Pass
import IGBlueprint.Lib.N28_2P3HlpRet
import IGBlueprint.Lib.N28_2P3HlpPhys
import IGBlueprint.Lib.N28_2P3HlpTail
import IGBlueprint.Lib.N28_2P9

/-!
# Node 28.2: the contact rule for two flow lines from one point

`cone_land` is the landing of the main path, `n28_2` the frozen statement of node 28.2. No hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N28_2Proof

open IGBlueprint IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P3

theorem cone_land {k : ℝ} (hk : flowing k) : ConeLand k :=
  cone_land_of hk exists_phys aemeas_tail ret_stop

/-- **Node 28.2.** -/
theorem n28_2 : IGBlueprint.Lib.Stm.n28_2 := N28_2P9.n28_2_from_land fun _ hk => cone_land hk

end IGBlueprint.Lib.N28_2Proof
