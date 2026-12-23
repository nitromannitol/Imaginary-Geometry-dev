import IGBlueprint.Lib.N43_3Fin
import IGBlueprint.Lib.N43_4Fin
import IGBlueprint.Lib.N44_1FinAsm
import IGBlueprint.Lib.N44_1FinFil
import IGBlueprint.Lib.N44_1FinPoc
import IGBlueprint.Lib.N44_1FinSub
import IGBlueprint.Lib.N44_1FinCod
import IGBlueprint.Lib.N44_1FinTur
import IGBlueprint.Lib.N44_1FinGro
import IGBlueprint.Lib.N44_1FinAgr
import IGBlueprint.Lib.N44_1FinNul
import IGBlueprint.Lib.N44_1FinRay
import IGBlueprint.Lib.N44_1FinBac
import IGBlueprint.Lib.N44_1FinOrd

/-!
# Node 44.1: ordered area filling for the full two-ended window above eight

`steps`: all eleven steps. `n44_1`: the node, from 43.3 and 43.4.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (flip)

/-- All steps are proved. -/
theorem steps : All :=
  { fill := fillStep, sub := subStep, code := codeStep, grow := growStep, agree := agreeStep, turn := turnStep, back := backStep,
    pocket := pocketStep, null := nullStep, ray := rayStep, order := orderStep }

/-- **Node 44.1.** -/
theorem n44_1 : Statement flip := of_steps steps N43_3Fin.n43_3_flip N43_4Fin.n43_4

end IGBlueprint.Lib.N44_1Fin
