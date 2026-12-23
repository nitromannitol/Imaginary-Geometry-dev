import IGBlueprint.Lib.Stm11_2
import IGBlueprint.Tubes
import IGBlueprint.Lib.N11_2FinAsm
import IGBlueprint.Lib.N11_2FinSca
import IGBlueprint.Lib.N11_2FinSweep
import IGBlueprint.Lib.N11_2FinPos
import IGBlueprint.Lib.N11_2FinSta
import IGBlueprint.Lib.N11_2FinGeo
import IGBlueprint.Lib.N11_2FinUp
import IGBlueprint.Lib.N11_2FinOff

/-!
# Node 11.2: uniform probability of a completion

`N11_2Fin.n11_2` has the type of the frozen statement. The parts: `scale` (free dilation of the chart), `sweep` (from the word of the
chord to two far marks, by node 11.1), `pos_of` (positive probability for two far marks) and `off`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_2Fin

/-- **Node 11.2.** -/
theorem n11_2 : IGBlueprint.Lib.Stm.n11_2 :=
  N11_2FinDefs.goal_of N11_2FinSca.scale N11_2FinBox.sweep
    (N11_2FinPos.pos_of N11_2FinSta.start N11_2FinGeo.geo N11_2FinUp.up N11_2FinOff.off) N11_2FinOff.off

end IGBlueprint.Lib.N11_2Fin
