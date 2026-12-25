import IGBlueprint.Lib.N76_1FinRefl
import MoT.Anc6Def
import MoT.S06O2N

/-!
# Words for 6.O4 (text Lemma 6.2): even harmonic functions of `e^{-z}` on the half-strip

A harmonic function on `x > 0` with zero normal derivative on the two sides, bounded at `+∞`, is a function
`g(e^{-z})` with `g` harmonic in the whole unit disk and even under conjugation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

/-- On `x > 0` the function `u` is `g(e^{-z})`, where `g` is harmonic in the unit disk and `g(ζ̄) = g(ζ)`. -/
def Reflects (u : ℂ → ℝ) : Prop :=
  ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (Metric.ball 0 1) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1, g (star ζ) = g ζ) ∧
    ∀ z ∈ points Anc6.rightStrip, u z = g (Complex.exp (-z))

/-- `u` is continuous up to the cut `x = 0`, and near the cut it has at most a small power singularity at the
two sides. -/
structure EdgeOK (u : ℂ → ℝ) : Prop where
  cont : ContinuousOn u {z | z ∈ stripArea ∧ 0 ≤ z.re}
  bdd : ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) δ, ∀ y ∈ Ioo 0 π, |u (S06O2.pt2 t y)| ≤ C * S06O2.dep y ^ (-(1 / 4) : ℝ)

/-- `∫ φ(z) e^{-n x} cos (n y) dz`. -/
def cf (φ : ℂ → ℝ) (n : ℕ) : ℝ := ∫ z : ℂ, φ z * (Real.exp (-(n * z.re)) * Real.cos (n * z.im))

/-- The density on the cut `{0} × (0, π)` with which the harmonic continuation is integrated:
`∑ c_n cos (n y) ∫ φ e^{-n x'} cos (n y')`, `c_0 = 1/π`, `c_n = 2/π`. It is the image of `φ` on the cut under
Brownian motion reflected at the two sides. -/
def swept (φ : ℂ → ℝ) (y : ℝ) : ℝ := ∑' n : ℕ, cf φ n * S06O2.wave n y

/-- The geometry `Anc6.FreeEnd` in the half-plane: `f` maps the strip into `ℍ`, the two sides of `x > 0` to real
points, the end `+∞` to the real point `V`, conformally in `e^{-z}`. The point `p` (real, or in `ℍ` outside the
component) is the place of the other singularity of the mean; it is not on the two sides. -/
structure HalfEnd (f : ℂ → ℂ) (V p : ℂ) : Prop where
  conf : Conf f quantumStrip hWin
  real : V.im = 0
  low : 0 ≤ p.im
  ne : p ≠ V
  out : p ∉ f '' stripArea
  sides : ∀ x : ℝ, 0 < x → ∀ y : ℝ, y = 0 ∨ y = π → ∃ ζ : ℂ, ζ.im = 0 ∧ ζ ≠ p ∧ ζ ≠ V ∧
    Tendsto f (𝓝[points quantumStrip] ((x : ℂ) + y * Complex.I)) (𝓝 ζ)
  analytic : ∃ ε > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 ε) ∧ InjOn g (Metric.ball 0 ε) ∧
    g 0 = V ∧ ∀ z ∈ points quantumStrip, Complex.exp (-z) ∈ Metric.ball 0 ε → f z = g (Complex.exp (-z))

/-- `G` is `f` in the coordinate `ζ = e^{-z}`, extended by reflection to the whole unit disk. -/
structure Ext (f : ℂ → ℂ) (V p : ℂ) (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (Metric.ball 0 1)
  sym : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G (star ζ) = star (G ζ)
  val : ∀ z ∈ points Anc6.rightStrip, G (Complex.exp (-z)) = f z
  zero : G 0 = V
  im_real : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ.im = 0 → (G ζ).im = 0
  ne_p : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ.im = 0 → G ζ ≠ p
  ne_V : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ.im = 0 → ζ ≠ 0 → G ζ ≠ V
  deriv_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, deriv G ζ ≠ 0

end MoT.S06O4
