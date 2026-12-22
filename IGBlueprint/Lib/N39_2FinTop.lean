import IGBlueprint.Lib.N39_2FinAkl
import IGBlueprint.Lib.N39_2FinAsm
import IGBlueprint.Lib.N39_2FinLift
import IGBlueprint.Lib.N39_2FinPt
import IGBlueprint.Lib.N39_2FinReader
import IGBlueprint.Lib.N39_2FinWall

/-!
# Node 39.2: a blocking pocket at two
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint

/-- **Node 39.2.** -/
theorem n39_2 (θ : ℝ) : ∃ d : AnnularTrial, d.setup θ ∧ d.onePoint :=
  n39_2_of_steps readerStep wallStep pocketStep (pointStep_of radStep) θ

end IGBlueprint.Lib.N39_2Fin
