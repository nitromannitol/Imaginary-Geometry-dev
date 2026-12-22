import IGBlueprint.S25Interior
import IGBlueprint.WallArrival
import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N43_3FinPos
import IGBlueprint.Lib.N43_3FinMea
import IGBlueprint.Lib.N43_3FinRstEnd

/-!
# Node 43.3

The assembly of the steps, from 25.6 and 27.6.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_2Fin

/-- **Node 43.3**, with `flip`, from 25.6 and 27.6. -/
theorem n43_3_of (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) : Statement flip :=
  have hG : GapStep := gapStep h27
  have hP : PositiveStep := positiveStep h25 (restartStep_of h25 hG Rst.valueStep)
  of_steps (frozen43_2 h25) (vertexStep h25) innerStep hG mirrorStep exchangeStep hP
    (measStep h25 h27 Rst.valueStep hP)

/-- **Node 43.3**, with `flip`. -/
theorem n43_3_flip : Statement flip := n43_3_of @IGBlueprint.n25_6 @IGBlueprint.n27_6

/-- **Node 43.3.** -/
theorem n43_3 : IGBlueprint.Lib.Stm.n43_3 := statement_iff.1 n43_3_flip

end IGBlueprint.Lib.N43_3Fin
