import IGBlueprint.Lib.Stm56_11
import IGBlueprint.S56ExamplesData
import IGBlueprint.Lib.N56_11FinChd
import IGBlueprint.Lib.N56_11FinPai
import IGBlueprint.Lib.N56_11FinAlv
import IGBlueprint.Lib.N56_11FinWin
import IGBlueprint.Lib.N56_11FinRst
import IGBlueprint.Lib.N56_11FinCir

/-!
# Node 56.11: variance restriction in the disk simplicity test

Proved without hypotheses; the input 55.1 is not used. The steps are in `N56_11FinDefs`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N56_11Fin

/-- **Node 56.11.** -/
theorem n56_11 : IGBlueprint.Lib.Stm.n56_11 := fun μ w =>
  assembly openStep simpleStep circStep chordStep pairStep aliveStep windowStep countStep μ w

end IGBlueprint.Lib.N56_11Fin
