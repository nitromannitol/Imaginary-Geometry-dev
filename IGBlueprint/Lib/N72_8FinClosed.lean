import IGBlueprint.Lib.N72_8FinTtcUse

/-!
# Nodes 72.8, 72.6 and 72.1 from the ground inputs alone

`rest`: no part of 72.8 is open. `n72_8_top`, `n72_6_top`, `n72_1_top` are the exact texts of the three nodes; the hypotheses are nodes which are proved elsewhere (33.2, 34.2, 34.3, 34.4,
25.6, 35.3, 42.2, 46.1).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

theorem rest : Rest := ⟨Ttc.turnSeenT hs h2 h3 h4 h25 h35 h42 h46⟩

/-- **72.8.** -/
theorem n72_8_top : Statement := n72_8_of_rest hs h2 h3 h4 h25 h35 h42 h46 (rest hs h2 h3 h4 h25 h35 h42 h46)

/-- **72.6.** -/
theorem n72_6_top : N72_6Fin.Statement := n72_6_of_rest hs h2 h3 h4 h25 h35 h42 h46 (rest hs h2 h3 h4 h25 h35 h42 h46)

/-- **72.1.** -/
theorem n72_1_top : N72_1Fin.Statement := n72_1_of_rest hs h2 h3 h4 h25 h35 h42 h46 (rest hs h2 h3 h4 h25 h35 h42 h46)

end IGBlueprint.Lib.N72_8Fin
