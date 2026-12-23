import IGBlueprint.Lib.Stm34_5
import IGBlueprint.Lib.N34_5FinAsm
import IGBlueprint.Lib.N34_5FinChAsm
import IGBlueprint.Lib.N34_5FinSam
import IGBlueprint.Lib.N34_5FinClk
import IGBlueprint.Lib.N34_5FinTip
import IGBlueprint.Lib.N34_5FinMes
import IGBlueprint.Lib.N34_5FinDsk
import IGBlueprint.Lib.N34_5FinPrj
import IGBlueprint.Lib.N34_5FinPin
import IGBlueprint.Lib.N34_5FinRea
import IGBlueprint.Lib.N34_5FinEdg
import IGBlueprint.Lib.N34_5FinRad
import IGBlueprint.Lib.N34_5FinDri
import IGBlueprint.Lib.N34_5FinAng
import IGBlueprint.Lib.N34_5FinCol
import IGBlueprint.Lib.N34_5FinRul
import IGBlueprint.Lib.N34_5FinLen
import IGBlueprint.Lib.N34_5FinWal
import IGBlueprint.Lib.N34_5FinLif
import IGBlueprint.Lib.N34_5FinLat
import IGBlueprint.Lib.N32_3Fin

/-!
# Node 34.5: projection of the ordinary plane contour

`n34_5_of`: the statement from 34.2, 34.3, 34.4 and from the step `GrowStep`, which is proved in `N34_5FinGro`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N34_5Fin

/-- The chain of disks of the contour, from `GrowStep`. -/
theorem chainStep_of_grow (g : GrowStep) : ChainStep :=
  chainStep_of radStep diamStep driveStep g angleStep colStep frameStep ruleStep lensStep wallStep liftStep lateStep

/-- **34.5** from 34.2, 34.3, 34.4 and `GrowStep`. -/
theorem n34_5_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (g : GrowStep) : IGBlueprint.Lib.Stm.n34_5 :=
  n34_5_asm h2 IGBlueprint.Lib.N32_3Fin.n32_3 h3 h4 (chainStep_of_grow g) sameStep clockStep tipStep measStep diskStep projStep pinStep
    readStep edgeStep

end IGBlueprint.Lib.N34_5Fin
