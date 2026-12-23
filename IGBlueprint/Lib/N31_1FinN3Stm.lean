import IGBlueprint.Lib.N27_1FinBkD
import IGBlueprint.Lib.N31_1FinN2Stm

/-!
# Node 31.1, piece N3: mesh points in separated windows at the banks

Deterministic. The ray `e` is stopped at the capacity time `0`, so its past has capacity one and the chart
`y ↦ exp (Psi e 0 y)` of its exterior is read in the cover of the disc. If the points `Y` are `ε`-dense in a fixed disc
and `ε ≤ c (m Λ)^{-κ}`, then `m` of them are seats of windows with relative distance `Λ`, all based in one bank of the
past. The constants do not depend on the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bk)
open IGBlueprint.Lib.N29_7Fin (Psi Vis)

/-- **Piece N3: seats at the banks of a ray at the capacity time zero.** -/
def WindowSeats : Prop :=
  ∃ (κ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ e : PlaneRay, N29_7Fin.Fine e →
    e.trace 0 ⊆ ball 0 C ∧ (∀ y : ℂ, Vis e 0 y → y.im ≤ 2 → Complex.exp (Psi e 0 y) ∈ ball (0 : ℂ) C) ∧
    ∀ (m : ℕ) (Λ ε : ℝ), 1 ≤ m → 1 ≤ Λ → 0 < ε → ε * (m * Λ) ^ κ ≤ c →
    ∀ Y : ℕ → ℂ, (∀ p ∈ closedBall (0 : ℂ) C, ∃ n, ‖Y n - p‖ ≤ ε) →
      ∃ (d : Side) (n : Fin m → ℕ) (y : Fin m → ℂ), Apart Λ y ∧
        (∀ j, ∀ x : ℝ, |x| ≤ Λ * (y j).im → (y j).re + x ∈ Bk d e 0) ∧
        ∀ j, Complex.exp (Psi e 0 (y j)) = Y (n j)

end IGBlueprint.Lib.N31_1Fin
