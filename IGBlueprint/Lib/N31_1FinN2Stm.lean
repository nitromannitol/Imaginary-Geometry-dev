import IGBlueprint.DiskWindow
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_1FinDsA

/-!
# Node 31.1, piece N2: separated windows of a Gaussian field

Pure Gaussian fields, no rays. The field `D` in the unit disc has the zero boundary law plus the harmonic mean `M`. The
window `j` is read through `wch (y j) v = exp (i (Re y + Im y · v))`, `v` in a half disc at the origin, with a correction
`L j`. The total mean `M ∘ wch (y j) + L j` is harmonic in the half disc of radius `4` and differs from the constant
`c' j` by at most `Im v`. The windows have relative distance `Λ` (`Apart`). If each reader `G j` has a mean at least `p`
in the model field with the constant boundary value `c' j`, then all readers fail together with a probability at most
`C m exp (-c Λ²) + (1 - p')^m`; the constants depend on `p` only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The window chart at the point `y` of the cover of the punctured disc: `I ↦ exp (i y)`, real points to the circle. -/
def wch (y : ℂ) (v : ℂ) : ℂ := Complex.exp (Complex.I * (y.re + y.im * v))

/-- Windows of relative radius `Λ` which are disjoint, also in the cover. -/
structure Apart (Λ : ℝ) {m : ℕ} (y : Fin m → ℂ) : Prop where
  pos : ∀ j, 0 < (y j).im
  small : ∀ j, Λ * (y j).im ≤ 1
  disj : ∀ i j, i ≠ j → ∀ n : ℤ, Λ * ((y i).im + (y j).im) < |(y i).re - (y j).re - 2 * π * n|

/-- **Piece N2: many separated windows do not fail together.** -/
def WindowTrials : Prop :=
  ∀ p : ℝ≥0∞, 0 < p → ∃ p' c C Λ₀ : ℝ, 0 < p' ∧ p' ≤ 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ Λ₀ ∧
    ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ (m : ℕ) (y : Fin m → ℂ), Apart Λ y →
    ∀ M : ℂ → ℝ, Harmonic D M → ∀ (c' : Fin m → ℝ) (L : Fin m → ℂ → ℝ),
      (∀ j, ContinuousOn (L j) (halfDisk 4)) →
      (∀ j, Harmonic (halfDisk 4) fun v => M (wch (y j) v) + L j v) →
      (∀ j, ∀ v ∈ halfDisk 4, |M (wch (y j) v) + L j v - c' j| ≤ v.im) →
    ∀ G : Fin m → Fld (hCap 2) → ℝ≥0∞, (∀ j, Measurable (G j)) → (∀ j u, G j u ≤ 1) →
      (∀ j, p ≤ ∫⁻ h, G j (restrictField (hCap 2) h) ∂gffLaw hWin fun _ => c' j) →
      ∫⁻ u, ∏ j, (1 - G j (pullAdd (hCap 2) (wch (y j)) (L j) u)) ∂gffLaw dWin M ≤
        ENNReal.ofReal (C * m * Real.exp (-c * Λ ^ 2) + (1 - p') ^ m)

end IGBlueprint.Lib.N31_1Fin
