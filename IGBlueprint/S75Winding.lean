import IGBlueprint.S75WindingData
import IGBlueprint.Lib.N75_1Fin
import IGBlueprint.Lib.N75_0Fin
import IGBlueprint.Lib.N75_0FinDir

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n75_0 (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    let P := wpLaw q ρ μ
    (∀ s : ℝ, IsBrownianReal (fun (t : ℝ≥0) (x : PlaneRay) =>
      -((ρ+2)*(x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s)/2+q*μ*t)/Real.sqrt q) P) ∧
    ∃ C > (0 : ℝ), ∀ᵐ e ∂P,
      (∀ t, |e.reciprocalCenter ρ t-e.reciprocalU t| ≤ fullTurn*|ρ|/(ρ+2)) ∧
      ∀ θ, negativeAngle e θ → ∃ b₀,
        (∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀) ∧
        ∀ R > 0, let T := e.firstRadius R
          Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧
            |θ T-e.reciprocalU T-b₀| ≤ C := by
  exact ⟨Lib.N75_0Fin.first_direct q ρ μ hq hρ, (Lib.N75_0Fin.corrected q ρ μ hq hρ).2⟩

theorem n75_1 (q ρ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ ∧ ρ < avoid q)
    (h : (wpTrace q ρ 0).map invertedReverse = wpTrace q ρ 0) :
    ∀ μ : ℝ, (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ := by
  exact Lib.N75_1Fin.n75_1 q ρ hq hρ h

end IGBlueprint
