import IGBlueprint.Lib.N69_2FinGapEnd
import IGBlueprint.Lib.N69_2Fin

/-!
# Node 69.2 with `GapStep` proved

`GapStep` follows from the inputs and `BankStep` (`gapStep_of_bank`), so `BankStep` is the only step which is left in `pieceStep_of_steps`, `n69_2_of_steps`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib

/-- **`PieceStep`** from the inputs and `BankStep`. -/
theorem pieceStep_of_bank (I : N68_1Fin.Inps) (hB : BankStep) : PieceStep := pieceStep_of_steps I hB (gapStep_of_bank I hB)

/-- **69.2** from the inputs and `BankStep`. -/
theorem n69_2_of_bank (I : N68_1Fin.Inps) (hB : BankStep) : Statement := n69_2_of_steps I hB (gapStep_of_bank I hB)

end IGBlueprint.Lib.N69_2Fin
