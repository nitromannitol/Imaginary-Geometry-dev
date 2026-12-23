import IGBlueprint.Lib.S2_N11_4FrWRoot
import IGBlueprint.Lib.S2_N11_4FrJoinLoc

/-!
# Node 11.4, the walk-free departure: the end

`departureStmtAt_free_C`, `departureStmtAt_free_U`: the departure comparison at the shape `free`, without hypotheses,
with `beyondC` or `beyondU` (which node 11.3 uses) for the room after a rear segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fre

theorem shrinks_beyondC : Shrinks beyondC := fun _ _ _ _ _ _ h hδ a t h0 h1 h2 => room_anti (h a t h0 h1 h2) hδ

theorem shrinks_beyondU : Shrinks N14_1FinTrcRom.beyondU := fun _ _ _ _ _ _ h hδ a t h0 h1 h2 =>
  room_anti (h a t h0 h1 h2) hδ

theorem rearRoomR_C : RearRoomR beyondC := rearRoomC

theorem rearRoomR_U : RearRoomR N14_1FinTrcRom.beyondU := rearRoomR_C.mono beyondU_of_beyondC

/-- **The walk-free departure**, with the room clause for continuous drivers. -/
theorem departureStmtAt_free_C : DepartureStmtAtR beyondC .free :=
  departureStmtAt_freeR shrinks_beyondC frontRoom rearRoomR_C

/-- **The walk-free departure**, with the room clause which node 11.3 uses. -/
theorem departureStmtAt_free_U : DepartureStmtAtR N14_1FinTrcRom.beyondU .free :=
  departureStmtAt_freeR shrinks_beyondU frontRoom rearRoomR_U

end IGBlueprint.Lib.N11_4FrW
