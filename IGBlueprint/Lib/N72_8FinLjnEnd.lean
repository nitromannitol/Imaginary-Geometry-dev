import IGBlueprint.Lib.N72_8FinLjp
import IGBlueprint.Lib.N72_8FinLjfFam
import IGBlueprint.Lib.N72_8FinLjfAcc
import IGBlueprint.Lib.N72_8FinLjr

/-!
# Node 72.8: `LandJoin`, proved from the ground inputs
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_8Fin

/-- **Before each landing over the circle the bank joins a held stage which starts at a cut of the old lap.** -/
theorem landJoin (h42 : N72_2Fin.Open42_2L) (hM : N72_4Fin.Merge) : LandJoin :=
  Ljn.landJoin_of hM (Ljp.cutPick_of h42) cutFam (landAcc hM) Ljn.cutRun

end IGBlueprint.Lib.N72_8Fin
