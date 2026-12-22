import IGBlueprint.Lib.Stm28_2
import IGBlueprint.Lib.N28_2FinPerTop
import IGBlueprint.Lib.N28_2P8fAll
import IGBlueprint.Lib.N28_2Fin

/-!
# Node 28.2: the closing file

`n28_2_of`: node 28.2 from the statements which are still open, `ConeLand` (P3) and `GateAhead` (P9). When a piece
arrives, its hypothesis is removed here.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N28_2Closing

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_2FinPer

/-- **`Persistence` for every flowing `k`** from the open pieces. -/
theorem persistence_open {k : ℝ} (hk : flowing k) (h3 : ConeLand k) (h9 : GateAhead k) : Persistence k :=
  persistence_from hk h3 h9 (N28_2P8.doubles hk)

/-- **Node 28.2** from the open pieces. -/
theorem n28_2_of (h3 : ∀ k, flowing k → ConeLand k) (h9 : ∀ k, flowing k → GateAhead k) :
    IGBlueprint.Lib.Stm.n28_2 :=
  n28_2_from (@N27_5Closed.n27_5) (fun k hk => persistence_open hk (h3 k hk) (h9 k hk))
    fun _ hk => N27_5Cnl.conicalHelpers hk

end IGBlueprint.Lib.N28_2Closing
