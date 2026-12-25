import IGBlueprint.Lib.PrintedP1TailTrunc

/-!
# The Caccioppoli identity for a harmonic function with finite energy near the boundary

The statement used to bound the energy of the difference of two grounded means by its square integral:
if `χ' u` is in the zero boundary space of `A`, with `χ' = 1` near the support of `χ`, and `u` is
harmonic on `A`, then the energy of `χ u` is the integral of `u² |∇χ|²`. No values of `u` at the
boundary are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ContDiff

namespace IGBlueprint.PrintedIV.Tail

/-- The energy bound of the cut-off by the square integral over the gradient of the cut-off. -/
def CaccioppoliStmt : Prop :=
  ∀ (A : Window), ZBAdmissible A → (points A).Nonempty →
    (∀ (c : ℂ) (R : ℝ), ∃ C : ℝ, ∀ f ∈ zeroSpace (points A),
      ∫ x in ball c R, f x ^ 2 ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2) →
    ∀ u χ χ' : ℂ → ℝ, IGBlueprint.Harmonic (points A) u →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → ContDiff ℝ ∞ χ' → HasCompactSupport χ' →
    (∀ z ∈ tsupport χ, χ' =ᶠ[𝓝 z] fun _ => 1) →
    dirichletMember A (fun z => χ' z * u z) →
    ∀ φ : Test A, (∫ z, χ z * u z * φ z) ^ 2 ≤
      (2 * π)⁻¹ * (∫ z in points A, ‖fderiv ℝ χ z‖ ^ 2 * u z ^ 2) * greenCov (points A) φ φ

end IGBlueprint.PrintedIV.Tail
