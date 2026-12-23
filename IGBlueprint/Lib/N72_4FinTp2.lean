import IGBlueprint.Lib.N72_4FinTop
import IGBlueprint.Lib.N72_4FinAes

/-!
# Node 72.4: the assembly from the four open steps

`SeenStep` and `GapUp` are proved (N72_4FinAes); `n72_4_of_four` is the node from the inputs of 72.3 and `LandEnd`, `GateEndStep`, `GateAeStep`, `TrapStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **72.4 from the four open steps** and the inputs of 72.3. -/
theorem n72_4_of_four (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (s2 : LandEnd) (s4 : GateEndStep) (s5 : GateAeStep) (s6 : TrapStep) : Statement := by
  have hS := N72_3Fin.Roo.stripLaw_of (N72_3Fin.Roo.highLaw_of hs h2 h25 h35 h42 h46) (N72_3Fin.Roo.lowLaw_of hs h2 h3 h4 h35)
  exact n72_4_of_steps hs h2 h3 h4 h25 h35 h42 h46 (gapUp hS) s2 (seenStep hS) s4 s5 s6

end IGBlueprint.Lib.N72_4Fin
