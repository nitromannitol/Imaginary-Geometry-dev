import IGBlueprint.Lib.N79_1PosFin
import IGBlueprint.Lib.N79_1RulCalTop
import IGBlueprint.Lib.N79_1RulStnAsm
import IGBlueprint.Lib.N79_1RulStnMet
import IGBlueprint.Lib.N79_1RulNulTop
import IGBlueprint.Lib.N79_1RulPasTop
import IGBlueprint.Lib.N79_1RulShw
import IGBlueprint.Lib.N79_1RulWalEnd
import IGBlueprint.Lib.N79_1RulNeaEnd
import IGBlueprint.Lib.N79_1RulOrdAsm
import IGBlueprint.Lib.N79_1RulLawAsm
import IGBlueprint.Lib.N79_1RulRaiTop
import IGBlueprint.Lib.N79_1RulLevTop
import IGBlueprint.Lib.N79_1RulWstPts
import IGBlueprint.Lib.N79_1RulEnd
import IGBlueprint.Lib.N79_1RulMrk
import IGBlueprint.Lib.N79_1RulMrkSec
import IGBlueprint.Lib.N79_1RulEgzEdg
import IGBlueprint.Lib.N79_1RulEgzGro
import IGBlueprint.Lib.N79_1RulEdg
import IGBlueprint.Lib.N79_1RulGro
import IGBlueprint.Lib.N79_1RulRdgFin
import IGBlueprint.Lib.N79_1RulRsdTop
import IGBlueprint.Lib.N79_1RulWtrTop
import IGBlueprint.Lib.N79_1RulLauFld

/-!
# Node 79.1, step 1b: `crossing_rules` from the parts which are still open

Open: `LaunchStep`, the two parts `StopRun`, `PastRun` of `MoveStep`, and `ApartStep`. All other steps are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1

theorem meetStep : N79_1RulOrd.MeetStep := N79_1RulStn.meetStep_of_near N79_1RulCal.calNear
theorem copyMeetStep : N79_1RulHld.CopyMeetStep := N79_1RulStn.copyMeetStep_of_near N79_1RulCal.calNear
theorem stayStep : N79_1RulMov.StayStep := N79_1RulStn.stayStep_of_near N79_1RulCal.calNear
theorem holdStep : N79_1Rul.HoldStep := N79_1RulHld.holdStep_of_parts copyMeetStep copyBaseStep N79_1RulMrk.markStep N79_1RulMrk.skipSecondStep
theorem neatStep : N79_1Rul.Law.NeatStep := N79_1Rul.Nea.neatStep_of copyMeetStep copyBaseStep N79_1RulMrk.markStep N79_1RulMrk.skipSecondStep
theorem nullStep : N79_1Rul.Rai.NullStep := N79_1RulNul.nullStep_of_meet copyMeetStep
theorem passStep : N79_1RulMov.PassStep := N79_1RulPas.passStep_of_meet copyMeetStep
theorem showStep : N79_1Rul.Rai.ShowStep := N79_1RulShw.showStep_of copyMeetStep
theorem levelWall : N79_1Rul.WallStep := N79_1RulWal.wallStep_of_contacts copyMeetStep copyBaseStep
theorem locStep : N79_1Rul.Law.LocStep := N79_1Rul.Loc.locStep_of_lines nearLines

theorem rail_and_sure (hL : N79_1Rul.Rai.LaunchStep) :
    (∀ second, N79_1Rul.RailStepOf second) ∧ N79_1Rul.Law.SureStep :=
  N79_1Rul.Rai.rail_and_sure locStep neatStep (rayStep_of_sides N79_1Rul.Rsd.sidesStep) hL showStep N79_1Rul.Egz.edgeZero N79_1Rul.Egz.growZero nullStep

theorem lawStep (hL : N79_1Rul.Rai.LaunchStep) : N79_1Rul.LawStep :=
  N79_1Rul.Law.lawStep_of locStep (rail_and_sure hL).2 neatStep N79_1Rul.Rdg.readStep

theorem levelStep (hL : N79_1Rul.Rai.LaunchStep) : N79_1Rul.LevelStep :=
  N79_1Rul.level_of levelWall (rail_and_sure hL).1 N79_1Rul.edgeStep N79_1Rul.growStep

theorem moveStep (h1 : N79_1RulWst.StopRun) (h3 : N79_1RulWst.PastRun) : N79_1Rul.MoveStep :=
  N79_1RulWst.moveStep_of_run holdStep h1 N79_1RulWtr.trackStep h3 stayStep passStep

theorem orderStep (h : N79_1RulOrd.ApartStep) : N79_1Rul.OrderStep :=
  N79_1RulOrd.orderStep_of meetStep baseStep N79_1RulMrk.markStep h

/-- **`crossing_rules` from the four open parts.** -/
theorem crossing_rules_of_four (hL : N79_1Rul.Rai.LaunchStep) (h1 : N79_1RulWst.StopRun)
    (h3 : N79_1RulWst.PastRun) (hA : N79_1RulOrd.ApartStep) : type_of% @IGBlueprint.crossing_rules :=
  N79_1Rul.crossing_rules_of_big (fun p hp h I a b c => crossing_positive p hp h I a b c) holdStep (lawStep hL) (levelStep hL) (moveStep h1 h3)
    (orderStep hA)

end IGBlueprint.Lib.N79_1
