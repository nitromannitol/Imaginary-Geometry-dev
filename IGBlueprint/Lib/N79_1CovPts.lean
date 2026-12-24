import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.S60ShoreData

/-!
# A flow line near its contacts with the real line: the text

`CoverHalf`: near a contact with the real line, a flow line of a half-plane field runs along flow lines of the same angle which start at
rational points near the contact and are stopped when they leave a small half disc.

Which contacts: all those at a time in `(0, 1)`, on both sides of the starting point, at a point where the boundary data have no true jump.
The condition is on the two one-sided values, so it also allows spurious points of the list of changes.
Such a contact is before the threshold, so the height there is between the two critical heights, and the words of the near lines are ready
(`ready` only speaks of the total weights at distance zero).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (limL limR)

/-- Outside the half disc of radius `r` about the real point `x`. -/
def discOut (x r : ℝ) : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - x‖ < r})ᶜ

/-- **A flow line runs, before and after each contact with the real line, along a line which starts near the contact.** -/
def CoverHalf : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ x θ : ℝ, (b.word k x θ).ready →
  ∀ᵐ h ∂b.law, (b.line k x θ h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (b.line k x θ h).run τ = realPt y₀ →
    limL b.value y₀ = limR b.value y₀ → ∀ r : ℝ, 0 < r → ∃ x' : ℚ, |x' - y₀| < r ∧ (b.word k x' θ).ready ∧
      ∃ a a' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧
        ((b.line k x θ h).part a a').subarc ((b.line k x' θ h).through (discOut x' r))

end IGBlueprint.Lib.N79_1Cov
