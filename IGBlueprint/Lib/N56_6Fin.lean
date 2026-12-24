import IGBlueprint.Lib.Stm56_6
import IGBlueprint.Lib.N56_6FinAsm
import IGBlueprint.Lib.N56_6FinTre
import IGBlueprint.Lib.N56_6FinPln
import IGBlueprint.Lib.N56_6FinTrn
import IGBlueprint.Lib.N56_6FinLoc
import IGBlueprint.Lib.N56_6FinAll
import IGBlueprint.Lib.N56_6FinBak
import IGBlueprint.Lib.N56_6FinFst
import IGBlueprint.Lib.N56_6FinHit

/-!
# Node 56.6: ordinary plane and original-circle spectra

`n56_6`: the frozen statement, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N56_6Fin

/-- **Node 56.6.** -/
theorem n56_6 : IGBlueprint.Lib.Stm.n56_6 :=
  frozen (n56_6_of_steps traceStep planeStep diskStep cutStep allStep backStep invStep firstStep richStep driftStep turnStep hitStep lawStep)

end IGBlueprint.Lib.N56_6Fin
