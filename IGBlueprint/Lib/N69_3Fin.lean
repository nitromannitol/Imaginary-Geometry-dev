import IGBlueprint.Lib.N69_3FinJst
import IGBlueprint.Lib.N69_3FinBnB
import IGBlueprint.Lib.N69_3FinAsm
import IGBlueprint.Lib.N69_4Fin
import IGBlueprint.Lib.N69_2FinStr
import IGBlueprint.Lib.N69_2FinGapAsm

/-!
# Node 69.3: Junction at a genuine landing

**`n69_3_of_bank`**: node 69.3 (`Statement`, the text of the shared main) from the inputs of 68.1 (`N68_1Fin.Inps`), 42.2, 62.6 (`N62_6Fin.Goal62_6`), 69.1 and the ONE open step `N69_2Fin.BankStep` of 69.2 (task Q692B).
`JunctStep`, `CopyStep`, `SeedStep`, `SepStep` are proved.
**`tailC_of_bank`** is the part after the seam for every alphabet, **`realized_of_bank`** the strong form with both extreme programs, which gives 69.4 (`n69_4_of_bank`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Open42_2)

/-- The clause of 62.6 which is used. -/
theorem rule62_6_of (h : N62_6Fin.Goal62_6) : Rule62_6 := fun K hK => (h K hK).1

/-- **The part after the seam**, for every alphabet. -/
theorem tailC_of_bank {A : Set ℝ} (hA : Alphabet A) (I : N68_1Fin.Inps) (h42 : Open42_2) (h62 : Rule62_6) (hB : N69_2Fin.BankStep) : TailC A :=
  N69_4Fin.tailC_two hA (N69_2Fin.strong_of_steps I hB (N69_2Fin.gapStep_of_bank I hB)) I.h66 h42 (bankStep_of hB) (junctStep h62 h42 hA)

/-- **69.3 and 69.4 in the strong form**, with the explicit journey and both extreme programs. -/
theorem realized_of_bank (h1 : N69_1Fin.Statement) (I : N68_1Fin.Inps) (h42 : Open42_2) (h62 : Rule62_6) (hB : N69_2Fin.BankStep) : Realized :=
  realized_of h1 (N69_2Fin.strong_of_steps I hB (N69_2Fin.gapStep_of_bank I hB)) I.h66 I.h35 (N69_4Fin.sideStep I.h66) (tailC_of_bank alphabet_rational I h42 h62 hB)

/-- **Node 69.3**, from its inputs and `BankStep` of 69.2. -/
theorem n69_3_of_bank (h1 : N69_1Fin.Statement) (I : N68_1Fin.Inps) (h42 : Open42_2) (h62 : N62_6Fin.Goal62_6) (hB : N69_2Fin.BankStep) : Statement := by
  intro D K w u hK hw hu hD
  filter_upwards [realized_of_bank h1 I h42 (rule62_6_of h62) hB D K w u hK hw hu hD] with g hg hl
  obtain ⟨l, Ψ, α, W, -, h, -⟩ := hg hl
  exact ⟨_, W, h.1⟩

/-- **Node 69.4** from the same hypotheses. -/
theorem n69_4_of_bank (h1 : N69_1Fin.Statement) (I : N68_1Fin.Inps) (h42 : Open42_2) (h62 : N62_6Fin.Goal62_6) (hB : N69_2Fin.BankStep) : N69_4Fin.Statement :=
  n69_4_text (realized_of_bank h1 I h42 (rule62_6_of h62) hB)

end IGBlueprint.Lib.N69_3Fin
