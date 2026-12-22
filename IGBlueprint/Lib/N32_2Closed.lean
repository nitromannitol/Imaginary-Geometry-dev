import IGBlueprint.Lib.Stm32_2
import IGBlueprint.Lib.N32_2Fin
import IGBlueprint.Lib.N32_2FinLine
import IGBlueprint.Lib.N32_2FinClock
import IGBlueprint.Lib.N32_2FinRead
import IGBlueprint.Lib.N32_2FinLaw
import IGBlueprint.Lib.N32_2FinArea

/-! # Node 32.2: the plane contour parametrized by area

All ten steps of the assembly in `N32_2Fin` are proved; this file puts them together. -/

namespace IGBlueprint.Lib.N32_2Fin

/-- **Node 32.2**, exactly as stated. -/
theorem n32_2 : IGBlueprint.Lib.Stm.n32_2 :=
  n32_2_of lineStep clockStep readStep lawStep areaStep

end IGBlueprint.Lib.N32_2Fin
