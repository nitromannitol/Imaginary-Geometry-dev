import IGBlueprint.Lib.N72_7FinFtuAsm
import IGBlueprint.Lib.N72_7FinFplFix
import IGBlueprint.Lib.N72_7FinFplLft
import IGBlueprint.Lib.N72_7FinFckTst
import IGBlueprint.Lib.N72_7FinFfl
import IGBlueprint.Lib.N72_7FinFdeIni
import IGBlueprint.Lib.N72_7FinFdeWlk
import IGBlueprint.Lib.N72_7FinFdeEnd
import IGBlueprint.Lib.N72_7FinFdeFst
import IGBlueprint.Lib.N72_7FinFca
import IGBlueprint.Lib.N72_7FinFsi

/-!
# Node 72.7: the turn at the foot

`turnStep` from its nine parts, and `FootStep` from the pictures near the foot (`NearStep`) alone.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin

theorem Fot.turnStep : Fot.TurnStep :=
  Fot.Tu.turnStep_of_parts Fot.Tu.Fde.initStep Fpl.pairStep Fpl.liftStep Fot.Fck.testStep Fot.Fck.readStep Fot.Tu.flowStep Fot.Tu.Fde.walkStep
    Fot.Tu.Fde.findStep Fot.Tu.Fde.endStep

theorem footStep_of_near (h42 : N72_2Fin.Open42_2L) (h : Fot.NearStep) : FootStep := Fca.footStep_of_three Fot.turnStep (Fot.sideStep h42) h

end IGBlueprint.Lib.N72_7Fin
