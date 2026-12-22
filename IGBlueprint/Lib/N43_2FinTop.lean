import IGBlueprint.Lib.Stm43_2
import IGBlueprint.Lib.N43_2Fin
import IGBlueprint.S31Nets

/-! # Node 43.2 from the repaired 25.6 -/

namespace IGBlueprint.Lib.N43_2Fin

theorem n43_2 (h25_6 : R25.Repaired25_6) : IGBlueprint.Lib.Stm.n43_2 :=
  n43_2_of IGBlueprint.n31_2 h25_6

end IGBlueprint.Lib.N43_2Fin
