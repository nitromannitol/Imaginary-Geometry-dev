import IGBlueprint.Lib.N76_8FinPar
import IGBlueprint.Lib.N76_8FinSme

/-!
# Node 76.8: failure of whole-plane reversal above eight

`n76_8_of`: the corrected agreed text (`Corrected76_8`), from 46.3 (only its first clause) and 74.0. Nodes 46.1, 74.2 and 74.3 are not used, and
of 75.0 only finished steps are used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 76.8 in the corrected text**, from the law of the projected path and 74.0. -/
theorem n76_8_of_trace (ht : TraceLaw8) (h74 : IGBlueprint.Lib.N74_0Fin.Goal) : Corrected76_8 :=
  assembly condStep pairStep windStep readStep paramStep sameStep ht h74

/-- **Node 76.8 in the corrected text**, from 46.3 and 74.0. -/
theorem n76_8_of (h46 : N46_3Fin.Stm46_3) (h74 : IGBlueprint.Lib.N74_0Fin.Goal) : Corrected76_8 := n76_8_of_trace (trace_of h46) h74

end IGBlueprint.Lib.N76_8Fin
