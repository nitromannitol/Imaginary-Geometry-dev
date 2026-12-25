import IGBlueprint.Chordal
import QuantumZipper.Proofs.Complex.UniformizerRight

/-! # Words for piece 11-J (two charts of a slit and of the whole curve)

The curve is `QuantumZipper.IsSimpleChord η`: continuous and injective on `[0,∞)`, `η 0 = 0`, `η t ∈ ℍ` for `t > 0`, `η t → ∞`.
The component of `ℍ \ η` next to the negative (positive) ray is `QuantumZipper.leftComponent η` (`rightComponent η`).
Real points of the boundary are read as limits from `ℍ`; the boundary value of a chart `F` is `extendFrom H F x`.
A side `s` is a `Side` of the imaginary geometry library, with `s.sign = -1` on the left and `1` on the right. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology QuantumZipper
open IGBlueprint (Side)

namespace MoT.S11J

/-- The component of `ℍ \ η` on the side `s`. -/
def sideComp (η : ℝ → ℂ) (s : Side) : Set ℂ := s.select (leftComponent η) (rightComponent η)

/-- `F` is a conformal map of `ℍ` onto `D` which takes the boundary points `0, a, ∞` to `0, b, ∞`. -/
structure Chart (D : Set ℂ) (a b : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  bij : BijOn F H D
  zero : Tendsto F (𝓝[H] 0) (𝓝 0)
  infty : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ)
  unit : Tendsto F (𝓝[H] (a : ℂ)) (𝓝 (b : ℂ))

/-- `F` is the chart `F_t` of the slit half-plane `ℍ \ η[0,t]` which belongs to the side `s`: it maps the real ray on the side `s` into
itself, `F(0) = 0` (so `0` is the access to `0` from the side `s`), `F(±1) = ±p`, `F(∞) = ∞`. (That the ray is mapped *onto* itself
follows and is not asked.) -/
structure SlitChart (η : ℝ → ℂ) (t : ℝ) (s : Side) (p : ℝ) (F : ℂ → ℂ) : Prop
    extends Chart (H \ η '' Icc 0 t) s.sign (s.sign * p) F where
  ray : ∀ x : ℝ, 0 < s.sign * x → ∃ y : ℝ, 0 < s.sign * y ∧ Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))

/-- The plane without the real ray which begins at distance `u` from `0` on the side opposite to `s`. -/
def cutPlane (s : Side) (u : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ -u < s.sign * z.re}

/-- `ψ` is the transition `F_t⁻¹ ∘ F`, extended to the real points at distance less than `u` on the side opposite to `s`, and to all
real points on the side `s`, and by reflection to `cutPlane s u`. -/
structure Transition (s : Side) (u : ℝ) (F Ft ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (cutPlane s u)
  inj : InjOn ψ (cutPlane s u)
  mem : ∀ z ∈ H, ψ z ∈ H
  comp : ∀ z ∈ H, Ft (ψ z) = F z
  conj : ∀ z ∈ cutPlane s u, ψ (starRingEnd ℂ z) = starRingEnd ℂ (ψ z)
  /-- `ψ` is real and increasing on the real points. -/
  real : ∀ x : ℝ, -u < s.sign * x → (ψ x).im = 0
  mono : StrictMonoOn (fun x : ℝ => (ψ x).re) {x | -u < s.sign * x}
  zero : ψ 0 = 0
  unit : ψ s.sign = s.sign
  /-- `F_t ∘ ψ = F` at the real points. -/
  bdry : ∀ x : ℝ, -u < s.sign * x → Tendsto Ft (𝓝[H] (ψ x)) (𝓝 (extendFrom H F x))
  /-- The explicit bound, real points included. -/
  bound : 32 ≤ u → ∀ z : ℂ, ‖z‖ ≤ u / 4 → ‖ψ z - z‖ ≤ 32 * ‖z‖ * (1 + ‖z‖) / u

end MoT.S11J
