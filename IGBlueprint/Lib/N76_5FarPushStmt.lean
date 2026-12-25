import IGBlueprint.S04Path

/-! Lemma 76.5, far field: the statement that a fixed test function, pushed through a univalent
map of an exterior domain with two-sided distortion bounds, has a uniformly bounded norm. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Real

namespace IGBlueprint.N765

/-- `G` is univalent outside the disc of radius `R`, of size `b` at infinity with distortion `K`,
and `s * b` stays in `[l₁, l₂]`. The pullback of `g` through `s * G` is a test function, supported
in a fixed annulus, with a bound on its norm which does not depend on `G`, `b` or `s`. -/
def FarPushStmt : Prop :=
  ∀ (K R l₁ l₂ : ℝ), 1 ≤ K → 0 < R → 0 < l₁ → l₁ ≤ l₂ → 8 * R ≤ Real.exp (-1) / (K * l₂) →
  ∀ g : PlaneTest, tsupport g ⊆ {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} →
  ∃ B : ℝ, ∀ (G : ℂ → ℂ) (b s : ℝ), DifferentiableOn ℂ G {w | R < ‖w‖} →
    InjOn G {w | R < ‖w‖} → 0 < b → 0 < s → l₁ ≤ s * b → s * b ≤ l₂ →
    (∀ w : ℂ, 2 * R ≤ ‖w‖ → b * ‖w‖ / K ≤ ‖G w‖ ∧ ‖G w‖ ≤ K * (b * ‖w‖) ∧
      b / K ≤ ‖deriv G w‖ ∧ ‖deriv G w‖ ≤ K * b) →
    ∃ ψ : PlaneTest,
      tsupport ψ ⊆ {w : ℂ | Real.exp (-1) / (K * l₂) ≤ ‖w‖ ∧ ‖w‖ ≤ K / l₁} ∧
      (∀ w : ℂ, 2 * R ≤ ‖w‖ → ψ w = s ^ 2 * ‖deriv G w‖ ^ 2 * g ((s : ℂ) * G w)) ∧
      (∀ w : ℂ, ‖w‖ < 2 * R → ψ w = 0) ∧ IGBlueprint.sobolevSq (1 / 8) ψ ≤ B

end IGBlueprint.N765
