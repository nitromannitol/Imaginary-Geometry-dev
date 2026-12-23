import IGBlueprint.Lib.N72_8FinLjtPic
import IGBlueprint.Lib.N72_8FinLjtRun

/-!
# Node 72.8: `LandJoinT`, from 42.2 and `Merge`
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_8Fin

/-- **The bank joins a stage rooted at a cut of the lap, and the walk of the cut covers the base by one strand and leaves the cap free.** -/
theorem landJoinT : N72_2Fin.Open42_2L → N72_4Fin.Merge → LandJoinT := fun h42 hM =>
  Ljt.landJoinT_of hM (Ljt.cutPickT_of h42) cutFam (landAcc hM) Ljt.cutRunT

end IGBlueprint.Lib.N72_8Fin
