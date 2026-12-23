import IGBlueprint.Lib.N78_MocKer
import IGBlueprint.Lib.N78_MotFin

/-!
# Node 78.1, the continuation: what is left of `OneContinueStep`

`contKernStep` (`N78_MocKer`) and `contThinStep` (`N78_MotFin`) leave `SeedThinStep` and `ContMergeStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Moc

/-- **`OneContinueStep`** from `SeedThinStep` and `ContMergeStep`. -/
theorem oneContinueStep_of_merge (hS : N78_Mco.SeedThinStep) (hM : ContMergeStep) : N78_Mco.OneContinueStep :=
  oneContinueStep_of' (N78_Mot.contThinStep hS) hM

end IGBlueprint.Lib.N78_Moc
