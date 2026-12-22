import IGBlueprint.Lib.N19_4FinLower
import IGBlueprint.Lib.N19_4FinFold
import IGBlueprint.Lib.N19_4FinBand
import IGBlueprint.Lib.N17_3FinGen

/-!
# Node 19.4: time reversal of the filling chord above eight

`truncatedForm`: for `K ≥ 8` the chord with weights `a, b > -2` is invariant under the reversed reflection exactly
when `min a d = min b d = d/2`, `d = crit K`. It is the composition of `lower` (weights above `d` can be replaced
by `d`), `neg` (a negative weight breaks the symmetry) and `band` (weights in `[0, d]`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **The truncated form for `K ≥ 8`.** -/
theorem truncatedForm : N19_5.TruncatedForm :=
  truncated (fun hK _ _ h => N17_3Fin.mirror_star hK h) lower neg band

/-- **Node 19.4.** -/
theorem n19_4 (K a b : ℝ) (hK : 8 < K) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw K a b) ↔ a = K/4-2 ∧ b = K/4-2 :=
  N19_5.n19_4_of_truncatedForm truncatedForm K a b hK ha hb

end IGBlueprint.Lib.N19_4Fin
