import IGBlueprint.Lib.N39_3FinAsm
import IGBlueprint.Lib.N39_3FinEne
import IGBlueprint.Lib.N39_3FinTrace
import IGBlueprint.Lib.N39_3FinFork
import IGBlueprint.Lib.N39_3FinTes
import IGBlueprint.Lib.N39_3FinGss
import IGBlueprint.Lib.N39_3FinCms
import IGBlueprint.Lib.N39_3FinLim

/-!
# Node 39.3: stability under a small-capacity obstacle
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint

/-- **Node 39.3.** -/
theorem n39_3 (θ : ℝ) (d : AnnularTrial) (hd : d.setup θ) (h : d.onePoint) : d.stable :=
  n39_3_of_steps energyStep traceStep forkStep testStep gaussStep cmStep limStep θ d hd h

end IGBlueprint.Lib.N39_3Fin
