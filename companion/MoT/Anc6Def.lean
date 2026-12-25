import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S03F1Def
import MoT.SrfLaws

/-!
# Words for the numbered statements of Section 6 (text §6, "Observations in moving strip charts")

The strip is `S = ℝ × (0, π)` (`quantumStrip`), `z = x + iy`; `exp` maps it onto `ℍ`, the end `-∞` to `0`
and the end `+∞` to `∞`.
* `mode n H`: the coefficient `a_n` of a field `H` on the strip, read from the distribution alone;
* `decay H u`: the function `P_u` of the text; `GoodModes H`: the conclusions of Lemma 6.1;
* `FreeGiven`: "conditionally on `𝒟` the field is free plus a mean, modulo constants";
* `Frame`: the half-plane or the disk, with the mean (6.3) `eq:kernelmean`;
* `mixField`: the mixed field on the right half-strip; `fresh d H`: the field beyond the cut `x = 0`
  minus the part of `eq:future` which is known at the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc6

/-- The open half-strips `x < 0` and `x > 0`. -/
def leftStrip : Window := win {z | z ∈ stripArea ∧ z.re < 0}
def rightStrip : Window := win {z | z ∈ stripArea ∧ 0 < z.re}

/-- The field seen from the vertical section at `x₀`: `H (· + x₀)`. -/
def slide (x₀ : ℝ) (H : Fld quantumStrip) : Fld quantumStrip :=
  S03F1.comp quantumStrip (fun z => z + x₀) H

/-- A field on `ℍ` with the marks `0, ∞` in the strip chart, `h ∘ exp + Q x`, and back. -/
def toStrip (γ : ℝ) (h : HField) : Fld quantumStrip := chg γ quantumStrip Complex.exp h
def ofStrip (γ : ℝ) (H : Fld quantumStrip) : HField := chg γ hWin Complex.log H

/-! ## The coefficients of a field on the strip -/

/-- The cutoff in the vertical variable (text, proof of 6.1): one at distance at least `2^{-l}` from
the edges, zero at distance at most `2^{-l-1}`. -/
def vCut (l : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition (2 ^ (l + 1) * y - 1) * Real.smoothTransition (2 ^ (l + 1) * (π - y) - 1)

/-- The test `c_n ψ(x) χ_l(y) cos(ny)` with `c_0 = 1/π`, `c_n = 2/π`. -/
def modeTest (n l : ℕ) (ψ : ℝ → ℝ) (z : ℂ) : ℝ :=
  (if n = 0 then 1 / π else 2 / π) * ψ z.re * vCut l z.im * Real.cos (n * z.im)

/-- `a` is the `n`-th vertical coefficient of `H`: `a_0(x) = π⁻¹ ∫₀^π H(x+iy) dy`,
`a_n(x) = 2 π⁻¹ ∫₀^π H(x+iy) cos(ny) dy`, a continuous function, read from the distribution on the open
strip by tests in `x` and cutoffs in `y`. -/
def IsMode (n : ℕ) (H : Fld quantumStrip) (a : ℝ → ℝ) : Prop :=
  Continuous a ∧ ∀ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    Tendsto (fun l => H (asTest quantumStrip (modeTest n l ψ))) atTop (𝓝 (∫ x, a x * ψ x))

/-- The coefficient `a_n` (zero if there is none; it is unique, `IsMode.unique`). -/
def mode (n : ℕ) (H : Fld quantumStrip) : ℝ → ℝ :=
  if h : ∃ a, IsMode n H a then h.choose else 0

/-- `P_u(x,y) = ∑_{n ≥ 1} a_n(u) e^{-n(x-u)} cos(ny)`, for `x > u`. -/
def decay (H : Fld quantumStrip) (u : ℝ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, mode (n + 1) H u * Real.exp (-((n + 1 : ℕ) : ℝ) * (z.re - u)) *
    Real.cos (((n + 1 : ℕ) : ℝ) * z.im)

/-- `sup_{[j,j+1]} |a_0| + ∑_{n ≥ 1} n^{-2} sup_{[j,j+1]} |a_n|`. -/
def modeSize (H : Fld quantumStrip) (j : ℤ) : ℝ≥0∞ :=
  (⨆ x ∈ Icc (j : ℝ) (j + 1), ‖mode 0 H x‖ₑ) +
    ∑' n : ℕ, (⨆ x ∈ Icc (j : ℝ) (j + 1), ‖mode (n + 1) H x‖ₑ) / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2

/-- **The conclusions of Lemma 6.1** for one field on the strip. -/
structure GoodModes (H : Fld quantumStrip) : Prop where
  /-- the coefficients exist as continuous functions -/
  exist : ∀ n, IsMode n H (mode n H)
  /-- `eq:polymodes` -/
  growth : ∃ C₀ : ℝ, ∀ j : ℤ, modeSize H j ≤ ENNReal.ofReal (C₀ * (1 + |(j : ℝ)|) ^ 3)
  /-- `P_u` is harmonic on `x > u` -/
  harm : ∀ u, Harmonic {z | u < z.re} (decay H u)
  /-- `P_u → 0` as `u → -∞`, with all derivatives, uniformly on each band `a ≤ x ≤ b` -/
  tail : ∀ (m : ℕ) (a b : ℝ), TendstoUniformlyOn (fun u z => iteratedFDeriv ℝ m (decay H u) z) 0
    atBot {z | z.re ∈ Icc a b}

/-- The rules `R n` read the coefficients at every cut from the field strictly to its left, in the chart
of the cut: so they commute with all translations at once. -/
def ReadLeft (R : ℕ → Fld leftStrip → ℝ) (H : Fld quantumStrip) : Prop :=
  ∀ n x₀, mode n H x₀ = R n (restrictField leftStrip (slide x₀ H))

/-! ## Conditional laws modulo constants -/

/-- On the event `E ∈ 𝒟`, given `𝒟`, the field `h` on `U` is the free field with kernel `K` plus the
mean `M`, modulo constants: tests of mass zero have the conditional characteristic function of the
normal law with mean `∫ M φ` and variance `∬ φ K φ`. (As `h` is linear this is the joint conditional law
of all these pairings.) Nothing is said about the additive constant of `h`. -/
structure FreeGivenOn {Ω : Type} (𝒟 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (U : Window) (K : ℂ → ℂ → ℝ) (M : Ω → ℂ → ℝ) (h : Ω → Fld U) : Prop where
  prob : IsProbabilityMeasure P
  le : 𝒟 ≤ mΩ
  event : MeasurableSet[𝒟] E
  meas : AEMeasurable h (P.restrict E)
  char : ∀ φ : Test U, ∫ z, φ z = 0 → ∀ᵐ ω ∂P, ω ∈ E →
    (P[E.indicator fun ω => cis (h ω φ) | 𝒟]) ω =
      charGaussian (∫ z, M ω z * φ z) (S03F1.pair K φ φ)

/-- The same without an event. -/
abbrev FreeGiven {Ω : Type} (𝒟 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (K : ℂ → ℂ → ℝ) (M : Ω → ℂ → ℝ) (h : Ω → Fld U) : Prop :=
  FreeGivenOn 𝒟 P univ U K M h

/-! ## The current chart: half-plane or disk -/

/-- The current chart `D = ℍ` or `D = 𝔻` of a reverse exploration. -/
inductive Frame
  | half
  | disk

def Frame.win : Frame → Window
  | .half => hWin
  | .disk => dWin

def Frame.ker : Frame → ℂ → ℂ → ℝ
  | .half => S03F1.kerH
  | .disk => S03F1.kerD

/-- `eq:kernelmean`: `m(z) = (2/γ) log|z-U| - (r/γ) log|z-V| - 1_{D = 𝔻} α₀ log|z|`, where `r = w + 2`
and `α₀ = Q - w/(2γ)`. In Section 7 the half-plane mean is used for every `r`. -/
def Frame.mean (D : Frame) (γ r : ℝ) (U V : ℂ) (z : ℂ) : ℝ :=
  2 / γ * Real.log ‖z - U‖ - r / γ * Real.log ‖z - V‖ -
    (match D with
    | .half => 0
    | .disk => (Q γ - (r - 2) / (2 * γ)) * Real.log ‖z‖)

theorem Frame.model (D : Frame) : S03F1.Model D.win D.ker := by
  cases D
  · exact .half
  · exact .disk

/-- The geometry of Lemma 6.2: `F` is a component chart from the strip into `D` such that all
logarithmic singularities (`U`, `V`, in the disk also `0`) lie outside the component; the two sides of
the right half-strip lie on the physical boundary, free of singularities at finite `x`; and the end
`+∞` is `V`, on a free arc: a relative neighbourhood of `V` is covered by the right half-strip, and `F`
extends conformally across the end in the coordinate `ζ = e^{-z}`. -/
structure FreeEnd (D : Frame) (F : ℂ → ℂ) (U V : ℂ) : Prop where
  conf : Conf F quantumStrip D.win
  tip : U ∈ frontier (points D.win)
  force : V ∈ frontier (points D.win)
  ne : U ≠ V
  zero : D = .disk → (0 : ℂ) ∉ F '' points quantumStrip
  sides : ∀ x : ℝ, 0 < x → ∀ y : ℝ, y = 0 ∨ y = π →
    ∃ ζ ∈ frontier (points D.win), ζ ≠ U ∧ ζ ≠ V ∧
      Tendsto F (𝓝[points quantumStrip] ((x : ℂ) + y * Complex.I)) (𝓝 ζ)
  near : ∃ ε > 0, Metric.ball V ε ∩ points D.win ⊆ F '' points rightStrip
  analytic : ∃ ε > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 ε) ∧
    InjOn g (Metric.ball 0 ε) ∧ g 0 = V ∧
    ∀ z ∈ points quantumStrip, Complex.exp (-z) ∈ Metric.ball 0 ε → F z = g (Complex.exp (-z))

/-- The part of `D` which is observed: the open exterior of the (relatively) closed right half-strip. -/
def exterior (D : Frame) (F : ℂ → ℂ) : Window :=
  win (points D.win \ closure (F '' points rightStrip))

/-! ## The field beyond the cut -/

/-- Covariance of the mixed field on `x > 0`, Dirichlet on the cut `x = 0` and free on the two
horizontal sides: with `u = e^{-z}`, `v = e^{-w}` it is
`-log|u-v| - log|u-v̄| + log|1-u v̄| + log|1-u v|`. In coordinates it is
`2 min(x,x') + ∑ (2/n)(e^{-n|x-x'|} - e^{-n(x+x')}) cos(ny) cos(ny')`: a radial Brownian motion of rate
two from zero and independent lateral modes. -/
def mixKer (z w : ℂ) : ℝ :=
  let u := Complex.exp (-z)
  let v := Complex.exp (-w)
  Real.log (norm (1 - u * star v)) + Real.log (norm (1 - u * v)) -
    Real.log (norm (u - v)) - Real.log (norm (u - star v))

/-- The law of the mixed field `G⁺`. -/
def mixField : Measure (Fld rightStrip) := gaussField rightStrip mixKer

/-- What is known at the cut of the field beyond it: `a_0(0) + d x + P_0(x,y)`. -/
def known (d : ℝ) (H : Fld quantumStrip) (z : ℂ) : ℝ := mode 0 H 0 + d * z.re + decay H 0 z

/-- The rest: `H - a_0(0) - d x - P_0` on `x > 0`. In `eq:future` this is `G⁺`. -/
def fresh (d : ℝ) (H : Fld quantumStrip) : Fld rightStrip :=
  restrictField rightStrip H - regular rightStrip (known d H)

end MoT.Anc6
