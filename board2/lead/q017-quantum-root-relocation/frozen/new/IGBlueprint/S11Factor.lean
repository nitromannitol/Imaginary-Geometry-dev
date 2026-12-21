import IGBlueprint.StripFactor

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def coversGates {n : ℕ} (a : Fin n → ℝ) :=
  (∀ i, |a i| ≤ 40) ∧
  ∀ s : Side, ∀ h ∈ ({0,4,7,8,11,12,15,16} : Set ℝ), s.sign*h ∈ range a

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
  sorry

end IGBlueprint
