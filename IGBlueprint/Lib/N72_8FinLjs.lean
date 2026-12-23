import IGBlueprint.Lib.N72_8FinLjsPic
import IGBlueprint.Lib.N72_8FinLjsRun

/-!
# Node 72.8: `LandJoinR`, from 42.2 and `Merge`
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_8Fin

/-- **The bank joins a stage rooted at a cut of the lap, and the walk of the cut covers the base by one strand.** -/
theorem landJoinR : N72_2Fin.Open42_2L → N72_4Fin.Merge → LandJoinR := fun h42 hM =>
  Ljs.landJoinR_of hM (Ljs.cutPickR_of h42) cutFam (landAcc hM) Ljs.cutRunR

end IGBlueprint.Lib.N72_8Fin
