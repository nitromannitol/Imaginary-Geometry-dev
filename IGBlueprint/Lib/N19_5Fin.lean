import IGBlueprint.Lib.N19_4Fin

/-!
# Node 19.5: the endpoint `K = 8`

The truncated form of 19.4 at `K = 8`, where `crit 8 = 0`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N19_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 19.5.** -/
theorem n19_5 (a b : ℝ) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw 8 a b) ↔ 0 ≤ a ∧ 0 ≤ b :=
  N19_5.n19_5_of_truncatedForm N19_4Fin.truncatedForm a b ha hb

end IGBlueprint.Lib.N19_5Fin
