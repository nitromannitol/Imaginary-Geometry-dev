import IGBlueprint.Lib.N34_5FinDriF
import IGBlueprint.Lib.N34_5FinDiaS

/-!
# Node 34.5, step `DriveStep`

`driveStep`: the driving function of the disks of the contour. The proof is in `N34_5FinDriA` to `N34_5FinDriF`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N34_5Fin

/-- **The driving function.** -/
theorem driveStep : DriveStep := driveStep_of diamStep

end IGBlueprint.Lib.N34_5Fin
