import IGBlueprint.Lib.N79_1PosRdy
import IGBlueprint.Lib.N79_1CovStp
import IGBlueprint.Lib.N79_1RulBasCov
import IGBlueprint.Lib.N79_1CloFin
import IGBlueprint.Lib.N79_1RulRpkTop
import IGBlueprint.Lib.N79_1RulCry
import IGBlueprint.Lib.N79_1RulRayTop
import IGBlueprint.Lib.N79_1RulLocTop

/-!
# Node 79.1: what follows from the covering of a line near a contact with the edge

`coverHalf` is proved, so `crossing_positive`, `BaseStep`, `CopyBaseStep`, `NearLines` and `PickStep` have no open input, and `RayStep` rests on
`SidesStep` alone.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1

/-- **The crossing has positive probability**, the piece `crossing_positive` of 79.1. -/
theorem crossing_positive : type_of% @IGBlueprint.crossing_positive :=
  N79_1Pos.crossing_positive_of_cover N79_1Cov.coverStep

theorem baseStep : N79_1RulOrd.BaseStep := N79_1RulBas.baseStep_of N79_1Cov.coverHalf

theorem copyBaseStep : N79_1RulHld.CopyBaseStep := N79_1RulBas.copyBaseStep_of N79_1Cov.coverHalf

theorem nearLines : N79_1Rul.Loc.NearLines := N79_1Clo.nearLines_of N79_1Cov.coverHalf

theorem pickStep : N79_1Rul.Ray.PickStep := N79_1Rul.Rpk.pickStep_of nearLines

theorem rayStep_of_sides (h : N79_1Rul.Ray.SidesStep) : N79_1Rul.Rai.RayStep := N79_1Rul.Ray.rayStep_of N79_1Rul.Ray.carryStep h pickStep

end IGBlueprint.Lib.N79_1
