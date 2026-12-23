import IGBlueprint.Lib.N35_3DiskField
import IGBlueprint.Lib.N49_3FinAsm
import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N49_3FinCut
import IGBlueprint.Lib.N49_3FinStr

/-!
# Node 49.3: two components at a split

The law of the disk field of an interior target is `N35_3.diskField35`. Neither 43.4 nor 47.2 is used.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N49_3Fin

/-- **49.3, two components at a split.** -/
theorem n49_3 : Statement :=
  have hD : DiskLaw := fun K w hK hw u hu ha => N35_3.diskField35 K w hK hw u hu ha
  statement_of cutStep loseStep halfStep (startStep hD) (runStep hD)

end IGBlueprint.Lib.N49_3Fin
