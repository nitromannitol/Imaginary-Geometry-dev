import IGBlueprint.Lib.N79_1RulPstVal
import IGBlueprint.Lib.N79_1RulLauEnd
import IGBlueprint.Lib.N79_1RulPstFrw
import IGBlueprint.Lib.N79_1RulPstMvlTop
import IGBlueprint.Lib.N79_1RulPstIns
import IGBlueprint.Lib.N79_1RulPstPor
import IGBlueprint.Lib.N79_1RulPstDtn

/-!
# `ValueStep` of node 79.1 from its six parts
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1RulPstVal

theorem valueStep : N79_1RulPst.ValueStep :=
  valueStep_of_open N79_1Rul.Lau.launchStep N79_1RulPstMvl.moveLevel N79_1RulPstFrw.freeWall N79_1RulDtn.diskTurn insideTwo pathOrder

end IGBlueprint.Lib.N79_1RulPstVal
