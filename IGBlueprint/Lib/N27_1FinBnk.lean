import IGBlueprint.Lib.N27_1FinBkB
import IGBlueprint.Lib.N27_1FinSees

/-!
# Node 27.1: the bank chart at an isolated visit

`Bank d e F L q s r φ A T`: a conformal chart `φ` from the half disc of radius `r` onto a one-sided
neighbourhood of the visit `s` of the ray `e`, on the side `d` in the straightening `F`, in the domain after
the time `q`. The real points go to the ray itself: `φ x = e.η (T x)` with `T 0 = s`. The function `A` is a
continuous argument of the divided differences of `φ` on the half disc (off the real diagonal), which carries the integer of the
lifted argument of the ray. All positions are centred at the seed of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The half disc with its real points. -/
def shd (r : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ < r}

/-- A chart at the bank of a ray. -/
structure Bank (d : Side) (e : PlaneRay) (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ) (q s r : ℝ) (φ : ℂ → ℂ)
    (A : ℂ → ℂ → ℝ) (T : ℝ → ℝ) : Prop where
  rpos : 0 < r
  diff : DifferentiableOn ℂ φ (halfDisk r)
  cont : ContinuousOn φ (shd r)
  inj : InjOn φ (shd r)
  out : ∀ w ∈ halfDisk r, φ w ≠ 0 ∧ ∀ t ≤ q, φ w ≠ e.η t
  time : ∀ x ∈ Ioo (-r) r, T x < q ∧ φ x = e.η (T x)
  zero : T 0 = s
  tcont : ContinuousOn T (Ioo (-r) r)
  mono : d.select (StrictMonoOn T (Ioo (-r) r)) (StrictAntiOn T (Ioo (-r) r))
  /-- The arc of the ray on the real axis of the straightening. -/
  real : ∀ x ∈ Ioo (-r) r, (F (φ x)).im = 0
  incr : StrictMonoOn (fun t => (F (e.η t)).re) (T '' Ioo (-r) r)
  side : ∀ w ∈ halfDisk r, d.sign * (F (φ w)).im < 0
  /-- The argument of the divided differences. It need not have a limit on the diagonal at a real point. -/
  acont : ContinuousOn (Function.uncurry A) {p | p.1 ∈ shd r ∧ p.2 ∈ shd r ∧ (p.1 = p.2 → 0 < p.1.im)}
  aarg : ∀ z ∈ shd r, ∀ w ∈ shd r, z ≠ w → ArgOf (A z w) ((φ w - φ z) / (w - z))
  adiag : ∀ w ∈ halfDisk r, ArgOf (A w w) (deriv φ w)
  asymm : ∀ z ∈ shd r, ∀ w ∈ shd r, A z w = A w z
  /-- The integer of the ray. -/
  arc : ∀ x₁ ∈ Ioo (-r) r, ∀ x₂ ∈ Ioo (-r) r, T x₁ < T x₂ →
    logSecants univ e.tipLog (T x₁) (T x₂) + expTurn (e.tipLog (T x₁)) (e.tipLog (T x₂)) =
      A x₁ x₂ + ((x₂ - x₁ : ℝ) : ℂ).arg
  /-- The points near the visit on this side are in the image. -/
  near : ∀ ρ > 0, ∀ᶠ z in 𝓝 (e.η s), d.sign * (F z).im < 0 → z ∈ φ '' halfDisk ρ

end IGBlueprint.Lib.N27_1Fin
