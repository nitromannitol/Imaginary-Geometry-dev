import IGBlueprint.Lib.N5_2FinC

/-!
# The pocket theorem: gates near a contact with the real line

A line `c` of the half-plane touches the real line at `Y` and makes an excursion which begins there (`PocketAfter`) or ends there (`PocketBefore`). Then lines of the
same field from near points of the real line meet the excursion near `Y`, and they stay near `Y` until then: a gate cuts the corner of the pocket off.

* The foot of a gate is the last contact of the gate line with the real line before it meets `c`. A gate line does touch the real line again right after its start, so the
  foot is in general not its start.
* The foot can be kept off a given null set `N` of the real line. In the chart of a path given its past, `N` is the part of the edge which its earlier turns have touched.
* The gate lines start in a given countable dense set `D` off `N`, for instance the rational points if they are not in `N`.

There is no condition on the contact except that the data have no jump there. The text is for steps and a line from `x` with the angle `θ`; a word is the case `x = 0`, `θ = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (limL limR)

/-- The arc of `L` from its time `a` to its time `b` is a gate: it goes from the real point `f` off `N` through the open half-plane and off `c` to the point `c.run s`, inside
the ball of radius `ρ` about `Y`. -/
structure Gate (c L : Curve) (N : Set ℝ) (Y ρ a b s f : ℝ) : Prop where
  zero_le : 0 ≤ a
  lt : a < b
  lt_one : b < 1
  foot : L.run a = realPt f
  off : f ∉ N
  inner : ∀ u ∈ Ioo a b, L.run u ∈ pt '' H ∧ L.run u ∉ c.trace
  hit : L.run b = c.run s
  small : ∀ u ∈ Icc (0:ℝ) b, L.run u ∈ pt '' ball (Y:ℂ) ρ

/-- **The pocket theorem, in the form for one law.** `N` is a null set and `D` a countable dense set off `N`. -/
def PocketGates : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ x θ : ℝ, (b.word k x θ).ready →
  ∀ N D : Set ℝ, volume N = 0 → D.Countable → Dense D → Disjoint D N →
    ∀ᵐ h ∂b.law, ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (b.line k x θ h).run τ = realPt Y → limL b.value Y = limR b.value Y → ∀ ρ : ℝ, 0 < ρ →
      -- the excursion after the contact: the foot is farther from the root
      (∀ τ₂ ∈ Ioc τ 1, (∀ u ∈ Ioo τ τ₂, (b.line k x θ h).run u ∈ pt '' H) →
        ∃ z ∈ D, (b.word k z θ).ready ∧ ∃ a t s f, Gate (b.line k x θ h) (b.line k z θ h) N Y ρ a t s f ∧ s ∈ Ioo τ τ₂ ∧ 0 < (f - Y) * (Y - x)) ∧
      -- the excursion before the contact: the foot is nearer to the root
      (∀ τ₁ ∈ Ico 0 τ, (∀ u ∈ Ioo τ₁ τ, (b.line k x θ h).run u ∈ pt '' H) →
        ∃ z ∈ D, (b.word k z θ).ready ∧ ∃ a t s f, Gate (b.line k x θ h) (b.line k z θ h) N Y ρ a t s f ∧ s ∈ Ioo τ₁ τ ∧ (f - Y) * (Y - x) < 0)

end IGBlueprint.Lib.N79_1Fed
