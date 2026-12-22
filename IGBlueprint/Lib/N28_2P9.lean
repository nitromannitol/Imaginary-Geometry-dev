import IGBlueprint.Lib.Stm28_2
import IGBlueprint.Lib.N28_2P9Top
import IGBlueprint.Lib.N28_2P9Low
import IGBlueprint.Lib.N28_2Closing

/-!
# Piece P9 of node 28.2: the frame at a contact made from ahead

`gate_ahead` has no hypothesis besides `flowing k`; `n28_2_from_land` is node 28.2 from the landing alone.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N28_2P9

open IGBlueprint IGBlueprint.Lib.N28_2FinPer

theorem gate_ahead {k : ℝ} (hk : flowing k) : GateAhead k := gate_ahead_of hk (exists_low hk)

/-- **Node 28.2** from the landing of the main path. -/
theorem n28_2_from_land (h : ∀ k : ℝ, flowing k → ConeLand k) : IGBlueprint.Lib.Stm.n28_2 :=
  N28_2Closing.n28_2_of h fun _ hk => gate_ahead hk

end IGBlueprint.Lib.N28_2P9
