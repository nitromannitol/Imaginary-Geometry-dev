import IGBlueprint.S10CrossData
import IGBlueprint.Lib.N10_8Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 10.8. The two tail directions are included. Heights and the finite
index set are chosen after the required spacing. Horizontal cuts satisfying
the bank controls qualify with arbitrarily small additional margins. -/
theorem n10_8 (k l r ε : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (he : 0 < ε) (p : ℝ) (hp : 0 < p) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ D D₀ : ℝ, D₁ ≤ D → 0 ≤ D₀ →
    ∀ (x y : ℝ) (rev : Bool), (x = 0 ∧ y = 0) ∨ comparableGaps ε x y →
    ∀ (f : SphereMap) {n : ℕ} (V : Fin n → LevelCut), CrossingSetup f V D₀ D →
      let μ := singleLaw k l r x y rev
      ((∀ i, (V i).horizontal f D₀) → ∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) ∧
      ((∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) →
        Sparse μ p (fun i c => ¬ (V i).test f D₀ D c)) := by
  exact Lib.N10_8Fin.n10_8 k l r ε hk hl hr he p hp

end IGBlueprint
