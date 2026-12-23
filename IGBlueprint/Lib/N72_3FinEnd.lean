import IGBlueprint.Lib.N72_2Fin
import IGBlueprint.Lib.N72_3Fin
import IGBlueprint.Lib.N72_3FinLapAsm
import IGBlueprint.Lib.N72_3FinNulRim
import IGBlueprint.Lib.N72_3FinRooInp
import IGBlueprint.Lib.N72_3FinCfg

/-!
# Node 72.3 from the nodes it uses

`n72_3_of`: all steps of the node are proved; what remains are nodes proved elsewhere and 46.1, which is used only for `8 ≤ K`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_3Fin

/-- **Node 72.3.** -/
theorem n72_3_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : Statement :=
  n72_3_of_72_2 (N72_2Fin.n72_2_of h42) lapStep nullStep (Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 Cfg.cfgStep)

end IGBlueprint.Lib.N72_3Fin
