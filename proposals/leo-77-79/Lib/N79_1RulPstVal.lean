import IGBlueprint.Lib.N79_1RulPstValAsm
import IGBlueprint.Lib.N79_1RulPstValHld
import IGBlueprint.Lib.N79_1RulPstValTrn
import IGBlueprint.Lib.N79_1RulFin

/-!
# `ValueStep` from its five open parts

Open: `MoveLevel`, `FreeWall` (fields), `DiskTurn`, `InsideTwo` (plane topology of the disks), `PathOrder` (half-plane). `LaunchStep` is the part of
`crossing_rules` with this name. Proved: `growTwo`, `pathTurn`, and `HeldTurn` from `LaunchStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib

theorem heldTurn (hL : N79_1Rul.Rai.LaunchStep) : HeldTurn := heldTurn_of N79_1.levelWall (N79_1.rail_and_sure hL).1

/-- **`ValueStep` from the open parts.** -/
theorem valueStep_of_open (hL : N79_1Rul.Rai.LaunchStep) (hM : MoveLevel) (hF : FreeWall) (hD : DiskTurn) (hI : InsideTwo) (hO : PathOrder) :
    N79_1RulPst.ValueStep := valueStep_of hM hF (heldTurn hL) hD hI hO pathTurn

end IGBlueprint.Lib.N79_1RulPstVal
