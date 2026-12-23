import IGBlueprint.Lib.N64_5FinBan
import IGBlueprint.Lib.N64_5FinRnd
import IGBlueprint.Lib.N59_1Fin

/-!
# Node 64.5: gluing the two lifted geometric frontiers

`n64_5_of`: 64.5 (`Statement` in `N64_5FinDefs`), from 35.3, 47.2, 57.2 and 64.4 in their wording. 34.4 is not used; 60.4
follows from 35.3 and 47.2, since 59.1 is proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib

/-- 64.5 with 60.4 as a hypothesis. -/
theorem n64_5_of_60_4 (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h60 : N60_4Fin.Statement) (h64 : N65_2Fin.Open64_4) :
    Statement :=
  statement_of_steps lapStep bandStep baseStep liftStep wordStep h35 h47 h57 h60 h64

/-- **64.5, gluing the two lifted geometric frontiers**, from 35.3, 47.2, 57.2 and 64.4. -/
theorem n64_5_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h64 : N65_2Fin.Open64_4) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H), ∀ᵐ g ∂w.field K, glue (fusedAt K w g u) :=
  n64_5_of_60_4 h35 h47 h57 (N60_4Fin.n60_4_of h35 h47 N59_1Fin.n59_1) h64

example (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h64 : N65_2Fin.Open64_4) : Statement := n64_5_of h35 h47 h57 h64

end IGBlueprint.Lib.N64_5Fin
