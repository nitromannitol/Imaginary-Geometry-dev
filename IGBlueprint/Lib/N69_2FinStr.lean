import IGBlueprint.Lib.N69_2Fin
import IGBlueprint.Lib.N69_3FinBan

/-!
# Node 69.2: the strong form, for the explicit journey `jny`

`strong_of_steps`: `N69_3Fin.Strong69_2`, the agreed input of 69.3 and 69.4, from the inputs and the two steps `BankStep`, `GapStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N69_2Fin

/-- **The strong form of 69.2** from the inputs and the two open steps. -/
theorem strong_of_steps (I : N68_1Fin.Inps) (hB : BankStep) (hG : GapStep) : N69_3Fin.Strong69_2 :=
  N69_3Fin.strong_of (stemStep_of I) unfoldStep sheetStep chordStep (resumeStep_of I) (pieceStep_of_steps I hB hG)

end IGBlueprint.Lib.N69_2Fin
