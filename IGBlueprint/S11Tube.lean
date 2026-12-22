import IGBlueprint.Tubes
import IGBlueprint.Lib.N11_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 11.2. Uniform over the rest of the word and over the shape beyond
the last gate. The short continuation to the artificial arc is the case
of terminal readings zero. The additive width of a strip is measured
after choosing the free dilation of the chord chart in Tube.room. -/
theorem n11_2 (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) :
    ∃ p : ℝ, 0 < p ∧ ∀ (d : ChordData) (T : Tube),
      d.good → d.bounded N B → T.valid → T.n ≤ N → T.room d r δ →
        p ≤ (T.complete d k).real univ := by
  exact Lib.N11_2Fin.n11_2 k δ B hk hd hB N r hr

end IGBlueprint
