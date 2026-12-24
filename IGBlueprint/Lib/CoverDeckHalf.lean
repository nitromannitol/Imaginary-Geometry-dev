import IGBlueprint.Lib.CoverDeck
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N5_2L

/-! The deck translations keep the closed half-plane. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.CoverDeck

open IGBlueprint IGBlueprint.Lib

theorem coverShift_half (n : ℤ) : MapsTo (coverShift n) (closure half) (closure half) := by
  refine N17_2Raw.mapsTo_exchange.comp (MapsTo.comp ?_ N17_2Raw.mapsTo_exchange)
  have h := N5_2L.translate_half (a := fullTurn*n) (by simp)
  exact h.closure_of_continuousOn (N5_2.continuous_translate _).continuousOn

end IGBlueprint.Lib.CoverDeck
