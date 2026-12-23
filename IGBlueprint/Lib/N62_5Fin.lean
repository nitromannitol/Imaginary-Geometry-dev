import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N62_5FinSea
import IGBlueprint.Lib.N62_5FinLaw
import IGBlueprint.Lib.N62_5FinVie
import IGBlueprint.Lib.N62_5FinLeg
import IGBlueprint.Lib.N62_5FinEnd
import IGBlueprint.Lib.N62_5FinRec

/-!
# Node 62.5: chords between the two access copies

**`n62_5`**: 62.5 (`N62_7Fin.Open62_5`), without hypotheses. The assembly is `goal_of`
(`N62_5FinTop.lean`); the input 62.1 is the proved theorem `N62_1Fin.statement`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N62_5Fin

/-- **Node 62.5.** -/
theorem n62_5 : N62_7Fin.Open62_5 :=
  goal_of N62_1Fin.statement seamStep lawStep viewStep legalStep endsStep recoverStep turnStep clearStep joinStep

end IGBlueprint.Lib.N62_5Fin
