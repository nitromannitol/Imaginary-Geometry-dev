import IGBlueprint.Lib.N34_5FinPinFl
import IGBlueprint.Lib.N34_5FinPinCo
import IGBlueprint.Lib.N34_5FinPinBk

/-!
# Node 34.5: the step `PinStep`

The integer of a mark, read in the chain at the level of the mark, and the index of the first ray of the mark have a difference which
does not depend on the mark. The pieces are `flowPiece`, `diskPiece`, `bankPiece` and `corePiece`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N34_5Fin

/-- **`PinStep`.** -/
theorem pinStep : PinStep := Pin.pinStep_of Pin.flowPiece Pin.diskPiece Pin.bankPiece Pin.corePiece

end IGBlueprint.Lib.N34_5Fin
