import IGBlueprint.Lib.N69_4FinSid
import IGBlueprint.Lib.N69_3FinBan
import IGBlueprint.Lib.N69_4FinSep
import IGBlueprint.Lib.N69_4FinSeeFin

/-!
# Node 69.4: "Seed to slit seam"

`Statement` (Lib/N69_4FinDefs) is the text of the shared main; `Strong` (Lib/N69_4FinStr) has besides the clause `W (extreme s) = geometricBanks K w u g s`.
Every step of this node itself is proved. The two theorems are conditional on 69.1, on 69.2 for the explicit journey, on parts of 66.3 and 35.3, and on the
programs in the copies after the seam: `TailC rationalAngles`, or the steps `BankStep` and `JunctStep` of 69.3 from which it follows, with 42.2 (`tailC_two`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint.Lib.N69_3Fin (Strong69_2 TailC alphabet_rational tailC_of)

/-- **69.4**, conditional on its inputs and `TailC`. -/
theorem n69_4_of (h1 : N69_1Fin.Statement) (h2 : Strong69_2) (h3 : TailC rationalAngles) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3) : Statement :=
  of_strong (strong_of' h1 h2 h3 h66 h35)

/-- **69.4 in the strong form**, conditional on its inputs and the five steps of 69.3. -/
theorem strong_of_steps (h1 : N69_1Fin.Statement) (h2 : Strong69_2) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3)
    (hC : N69_3Fin.CopyStep rationalAngles) (hJ : N69_3Fin.JunctStep rationalAngles) (hB : N69_3Fin.BankStep) (hS : N69_3Fin.SeedStep rationalAngles)
    (hP : N69_3Fin.SepStep) : Strong :=
  strong_of' h1 h2 (tailC_of alphabet_rational h66 hC hJ hB hS hP) h66 h35

/-- **The part after the seam, for every alphabet**, from `BankStep` and `JunctStep`: the steps `CopyStep`, `SeedStep` and `SepStep` are proved. -/
theorem tailC_two {A : Set ℝ} (hA : N69_3Fin.Alphabet A) (h2 : Strong69_2) (h66 : N56_9Fin.Used66_3) (h42 : N47_2Fin.Open42_2) (hB : N69_3Fin.BankStep)
    (hJ : N69_3Fin.JunctStep A) : TailC A :=
  tailC_of hA h66 (N69_3Fin.copyStep h42 hA) hJ hB (seedStep h2 h66 hB hA) sepStep

/-- **69.4 in the strong form**, conditional on its inputs, 42.2 and the two steps `BankStep` and `JunctStep`. -/
theorem strong_of_two (h1 : N69_1Fin.Statement) (h2 : Strong69_2) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2)
    (hB : N69_3Fin.BankStep) (hJ : N69_3Fin.JunctStep rationalAngles) : Strong :=
  strong_of' h1 h2 (tailC_two alphabet_rational h2 h66 h42 hB hJ) h66 h35

end IGBlueprint.Lib.N69_4Fin
