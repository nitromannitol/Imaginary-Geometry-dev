import IGBlueprint.Lib.N50_2FinZEnd
import IGBlueprint.Lib.N50_2FinYLow

/-!
# Node 50.2: the step `LastStep`

`lastStep : LastStep`, from `lastStep_shf` and the fields of the lower disks at the place of the target (`lowOne`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N50_2Fin

/-- **The host of each target.** -/
theorem lastStep : LastStep := lastStep_shf lowOne

end IGBlueprint.Lib.N50_2Fin
