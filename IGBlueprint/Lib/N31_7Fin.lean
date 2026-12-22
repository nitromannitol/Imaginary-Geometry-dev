import IGBlueprint.Lib.Stm31_7
import IGBlueprint.Lib.N31_7FinAsm
import IGBlueprint.Lib.N31_7FinSep
import IGBlueprint.Lib.N31_7FinWorld
import IGBlueprint.Lib.N31_7FinDim
import IGBlueprint.Lib.N31_7FinMa
import IGBlueprint.Lib.N31_7FinHe

/-!
# Node 31.7: interfaces on finitely many opposite rays

`n31_7`: the frozen statement, without hypotheses, from the proved steps. `n31_7_of` is the same from `HeightStep` (the difference
of the integers of two samples with the same additional geometries is the same for two rays which meet before their exits).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N31_7Fin

/-- Node 31.7 from `HeightStep`. -/
theorem n31_7_of (hH : HeightStep) : IGBlueprint.Lib.Stm.n31_7 :=
  n31_7_of_steps worldStep sepStep hH matchStep dimStep sobStep remStep

/-- **Node 31.7.** The frozen statement. -/
theorem n31_7 : IGBlueprint.Lib.Stm.n31_7 := n31_7_of heightStep

end IGBlueprint.Lib.N31_7Fin
