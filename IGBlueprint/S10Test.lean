import IGBlueprint.S10TestData
import IGBlueprint.StripChain
import IGBlueprint.Lib.N10_9Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 10.9. Uniform in the starting level and the invariant law. The list
can in particular be a fixed list of multiples of the spacing. -/
theorem n10_9 (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    (e : End) (b q : ℝ) (hb : 0 < b) (hq : 0 < q) (n : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ L₀ R : ℝ, 0 < L₀ ∧ 0 < R ∧ ∀ L : ℝ, L₀ ≤ L → ∀ a : Fin n → ℝ,
      (∀ i, |a i| ≤ B*L) → ∃ T : BandTests, T.view ≤ R*L ∧
        T.valid p e b L a ∧ T.works p k e L q := by
  exact Lib.N10_9Fin.n10_9 p k hp hw hk e b q hb hq n B hB

end IGBlueprint
