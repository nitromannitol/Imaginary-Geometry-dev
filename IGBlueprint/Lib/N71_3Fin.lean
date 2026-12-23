import IGBlueprint.Lib.N71_3FinLen
import IGBlueprint.Lib.N71_3FinOff
import IGBlueprint.Lib.N71_3FinDsk
import IGBlueprint.Lib.N71_3FinNea

/-!
# Node 71.3, "Opposite side and zero letter at six"

`n71_3_of`: the node with the band `oppositeBank`, from `N56_9Fin.Used66_3`, a part of 66.3. The inputs 70.2, 71.1 and 51.4 are not used.
-/

namespace IGBlueprint.Lib.N71_3Fin

/-- **Node 71.3.** -/
theorem n71_3_of (h66 : Used66_3) : Statement := statement_of nearStep lensStep diskStep offStep h66

end IGBlueprint.Lib.N71_3Fin
