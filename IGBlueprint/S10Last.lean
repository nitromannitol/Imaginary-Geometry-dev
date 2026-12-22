import IGBlueprint.S10LastData
import IGBlueprint.Lib.N10_6Final
import IGBlueprint.Bands
import IGBlueprint.Updates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 10.6. A coupling with a *fresh* sample given the stopped data.
The estimate concerns failure jointly with completion, with no conditioning
of the fresh sample on the future of the original chord. -/
theorem n10_6 (k : ℝ) (hk : ordinary k) (l r : List ℝ) :
    ∃ ε C c δ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    -2 < w.total .right →
      ReverseCost k (w.total .left) (w.total .right) ε C δ ∧
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
        FreshComparison k w b R ε (C*R^(-c)) := by
  exact IGBlueprint.Lib.N10_6.fresh_comparison k hk l r

end IGBlueprint
