import IGBlueprint.S11FactorData
import IGBlueprint.StripFactor
import IGBlueprint.Lib.N11_4Nodes

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 11.4. For every regular compact model family, take the finite
symmetric refinement. The assertion applies simultaneously to every
compatible copy, with broad exterior conditions only. The nonvacuous
coverage clause allows the first fitting longer label at a vertex to
be used at both incident steps. -/
theorem n11_4 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L := by
  exact Lib.N11_4.node11_4 k hk p hp hw

end IGBlueprint
