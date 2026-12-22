import IGBlueprint.Lib.N17_3FinCrit
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Derivatives

/-!
# Node 17.3: corrected III 1.1 and 1.2

`n17_3`: for `4 < K < 8` the counterflow chord with two adjacent weights, both at least `K/2 - 4`, is reversible, and
so is the chord without weights. The critical weights are `crit_star`, the general weights follow by `gen_star`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib

/-- Reversal for all weights above the critical one. -/
theorem adjacent (K a b : ℝ) (hK : narrow K) (ha : crit K ≤ a) (hb : crit K ≤ b) : AdjacentReversal K a b := by
  have hK0 : 0 < K := by linarith [hK.1]
  refine N3_2.adjacentReversal_of_invariance hK0 ?_
  rw [← N3_2.star_map]
  exact gen_star hK ha hb (crit_star hK)

/-- **17.3.** -/
theorem n17_3 (K a b : ℝ) (hK : narrow K) (ha : crit K ≤ a) (hb : crit K ≤ b) :
    AdjacentReversal K a b ∧ AdjacentReversal K 0 0 ∧
      reverseLaw (chordal K .bare) = chordal K .bare := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h0 : crit K ≤ 0 := (N17_1Fin.crit_lt hK).le
  refine ⟨adjacent K a b hK ha hb, adjacent K 0 0 hK h0 h0, ?_⟩
  rw [← N14_2.zero_pair hK0, reverse_eq, gen_star hK h0 h0 (crit_star hK)]
  exact N3_2.adj_mirror K 0 0 hK0

end IGBlueprint.Lib.N17_3Fin
