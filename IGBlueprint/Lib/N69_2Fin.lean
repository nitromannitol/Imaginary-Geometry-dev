import IGBlueprint.Lib.N69_2FinResG
import IGBlueprint.Lib.N69_2FinPcs

/-!
# Node 69.2: the finite sequence of slit copies

`n69_2_of_steps`: the node (`Statement`, the wording of the shared main) from the inputs `N68_1Fin.Inps` and the two steps `BankStep`, `GapStep` of `N69_2FinPcs`, which are
hypotheses here. The other steps are proved: `stemStep_of`, `unfoldStep`, `sheetStep`, `chordStep`, `resumeStep_of`, `pieceStep_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The order of the lifted band (66.3). -/
theorem lift_ordered (h : N56_9Fin.Used66_3) (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (geometricBanks K w u g).ordered (fullLift K w u g) := by
  filter_upwards [(h K w u hK hw hu).1.2.2] with g h1
  exact h1.1.2.2.2.2.1.1

/-- **`PieceStep`** from the two open steps. -/
theorem pieceStep_of_steps (I : N68_1Fin.Inps) (hB : BankStep) (hG : GapStep) : PieceStep := pieceStep_of (lift_ordered I.h66) hB hG

/-- **69.2** from the inputs and the two open steps. -/
theorem n69_2_of_steps (I : N68_1Fin.Inps) (hB : BankStep) (hG : GapStep) : Statement :=
  n69_2_steps (stemStep_of I) unfoldStep sheetStep chordStep (resumeStep_of I) (pieceStep_of_steps I hB hG)

end IGBlueprint.Lib.N69_2Fin
