import IGBlueprint.S75WindingData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n75_0 (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    let P := wpLaw q ρ μ
    (∀ s : ℝ, ∃ N : Measure (ℝ≥0 → ℝ),
      IsBrownianReal (fun t B => B t) N ∧
      HasLawOn N (fun B t => -2*(Real.sqrt q*B t+q*μ*t)/(ρ+2))
        (P.map (fun x t => x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s))) ∧
    ∃ C > (0 : ℝ), ∀ᵐ e ∂P,
      (∀ t, |e.reciprocalCenter ρ t-e.reciprocalU t| ≤ fullTurn*|ρ|/(ρ+2)) ∧
      ∀ θ, negativeAngle e θ → ∃ b₀,
        (∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀) ∧
        ∀ R > 0, let T := e.firstRadius R
          Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧
            |θ T-e.reciprocalU T-b₀| ≤ C := by
  sorry

theorem n75_1 (q ρ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ ∧ ρ < avoid q)
    (h : (wpTrace q ρ 0).map invertedReverse = wpTrace q ρ 0) :
    ∀ μ : ℝ, (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ := by
  sorry

end IGBlueprint
