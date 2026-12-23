import IGBlueprint.Tubes

/-! The statement of node 11.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 11.2. -/
abbrev n11_2 : Prop :=
  ∀ (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s),
    ∃ p : ℝ, 0 < p ∧ ∀ (d : ChordData) (T : Tube),
      d.good → d.bounded N B → T.valid → T.n ≤ N → T.room d r δ →
        p ≤ (T.complete d k).real univ

end IGBlueprint.Lib.Stm
