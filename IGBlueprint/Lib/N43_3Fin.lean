import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N43_3FinPos
import IGBlueprint.Lib.N43_3FinMea
import IGBlueprint.Lib.N43_3FinRstEnd

/-!
# Node 43.3

`n43_3_of` is the statement of 43.3 with the repaired orientation flip `flip` in the place of the frozen `flipField`, which is
constant and makes the frozen text false. The other group's repository has the same text with `flip` as `flipField`. Open inputs:
27.6 as frozen, and 43.2 through the repaired 25.6 in the wording of the other group (`N43_2Fin.R25.Repaired25_6`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_2Fin

/-- **Node 43.3**, with the repaired flip, from the repaired 25.6 and 27.6. -/
theorem n43_3_of (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) : Statement flip :=
  have hG : GapStep := gapStep h27
  have hP : PositiveStep := positiveStep h25 (restartStep_of h25 hG Rst.valueStep)
  of_steps (frozen43_2 h25) (vertexStep h25) innerStep hG mirrorStep exchangeStep hP (measStep h25 h27 Rst.valueStep hP)

end IGBlueprint.Lib.N43_3Fin
