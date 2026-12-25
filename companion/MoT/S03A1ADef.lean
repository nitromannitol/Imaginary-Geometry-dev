import MoT.SrfMeas
import MoT.S03F1A

/-!
# Words for the existence of the area (text §3.3, Lemma 3.1, bulk half)

`IsMoll φ`: the smooth averages of the text. `molDens`: the density of `areaDens` with any such `φ`.
`AreaKer U K`: the covariances for which the argument works. `AreaConv γ β P h`: the conclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1A

/-- "A smooth probability density, supported compactly in the open unit disk (radial)". Only `φ = 0`
off the open disk is asked. -/
structure IsMoll (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  nonneg : ∀ z, 0 ≤ φ z
  mass : ∫ z, φ z = 1
  supp : ∀ z, 1 ≤ ‖z‖ → φ z = 0
  radial : ∀ (a : Circle) (z : ℂ), φ (a * z) = φ z

/-- `M_ε(dz)/dz = ε^{k/2} e^{-k I_φ/2} exp (γ (h, φ_{ε,z}))`, `ε = e^{-s}`: the density `areaDens` with
any `φ` in the place of `bulkBump` (`molDens_bulk`). -/
def molDens (γ : ℝ) (φ : ℂ → ℝ) {U : Window} (h : Fld U) (s : ℝ) (z : ℂ) : ℝ :=
  if Metric.closedBall z (Real.exp (-s)) ⊆ points U then
    Real.exp (-(γ ^ 2 / 2) * (s + logEnergy φ)) *
      Real.exp (γ * h (asTest U (atScale φ z s)))
  else 0

theorem molDens_bulk (γ : ℝ) {U : Window} (h : Fld U) : molDens γ bulkBump h = areaDens γ h := rfl

/-- The covariance kernels of the text on `U`: `K(z,w) = -log|z-w| + g(z,w) - a(z) - a(w)` with `g`
harmonic in each variable and continuous, `a` continuous. With `a = 0` these are the kernels of zero
boundary, free and mixed fields inside the domain; `a` comes from the pin. -/
structure AreaKer (U : Window) (K : ℂ → ℂ → ℝ) : Prop where
  ker : S03F1.Ker U K
  split : ∃ (g : ℂ → ℂ → ℝ) (a : ℂ → ℝ),
    (∀ z ∈ points U, ∀ w ∈ points U, K z w = -Real.log ‖z - w‖ + g z w - a z - a w) ∧
    (∀ w ∈ points U, InnerProductSpace.HarmonicOnNhd (fun z => g z w) (points U)) ∧
    ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (points U ×ˢ points U) ∧ ContinuousOn a (points U)

/-- **Existence of the area of the random field `h`, with the rate `e^{-β s} = ε^β`.**
(1) Almost surely `A_j → qArea γ h` vaguely on `U`.
(2) For every continuous `f` with compact support in `U` and every smooth average `φ`, the approximants
`M_ε(f)` converge in `L¹(P)` to `∫ f d(qArea γ h)`; so the limit does not depend on `φ`. The error is at
most `C ε^β`, which is summable along `ε = e^{-2^j}`. -/
def AreaConv (γ β : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {U : Window} (h : Ω → Fld U) :
    Prop :=
  (∀ᵐ ω ∂P, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ (h ω)) (qArea γ (h ω))) ∧
  ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ points U →
    Integrable (fun ω => ∫ z, f z ∂qArea γ (h ω)) P ∧
    ∀ φ : ℂ → ℝ, IsMoll φ → ∃ C s₀ : ℝ, ∀ s, s₀ ≤ s →
      Integrable (fun ω => ∫ z, f z * molDens γ φ (h ω) s z) P ∧
      ∫ ω, |(∫ z, f z * molDens γ φ (h ω) s z) - ∫ z, f z ∂qArea γ (h ω)| ∂P ≤ C * Real.exp (-β * s)

/-- **Two regularizations of a log-correlated field at the same scale** `ε = e^{-L}` on a set `S` of base
points, with covariance `l log(1/|t-u|)`; the general form of the argument with thick points (area:
`l = 1`, dimension 2; length: `l = 2`, dimension 1). `W 0` is a coarse average, on which the good event
`{W 0 t ≤ α L}` is put; `W 1`, `W 2` are the regularizations to be compared. `δ(t,u)` bounds the
covariance of `W 1 t - W 2 t` with everything at `u`; near the diagonal `δ = 1` and nothing is asked. -/
structure ThickPair {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] (P : Measure Ω) (S : Set T)
    (l C L : ℝ) (δ : T → T → ℝ) (W : Fin 3 → T → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable fun p : T × Ω => W i p.1 p.2
  gauss : IsGaussianProcess (fun (p : Fin 3 × S) ω => W p.1 p.2 ω) P
  mean : ∀ i, ∀ t ∈ S, ∫ ω, W i t ω ∂P = 0
  var_ge : ∀ t ∈ S, 1 ≤ cov[W 0 t, W 0 t; P]
  var_le : ∀ t ∈ S, cov[W 0 t, W 0 t; P] ≤ l * L + C
  coarse_ge : ∀ t ∈ S, ∀ i : Fin 2, l * L - C ≤ cov[W 0 t, W i.succ t; P]
  coarse_le : ∀ t ∈ S, ∀ i : Fin 2, cov[W 0 t, W i.succ t; P] ≤ l * L + C
  coarse_eq : ∀ t ∈ S, cov[W 0 t, W 1 t; P] = cov[W 0 t, W 2 t; P]
  cmp : ∀ i j : Fin 2, ∀ t ∈ S, ∀ u ∈ S,
    cov[W i.succ t, W j.succ u; P] ≤ cov[W 0 t, W j.succ u; P] + C
  δ_meas : Measurable fun p : T × T => δ p.1 p.2
  δ_nonneg : ∀ t u, 0 ≤ δ t u
  δ_le : ∀ t u, δ t u ≤ 1
  far : ∀ t ∈ S, ∀ u ∈ S, δ t u = 1 ∨
    ∀ j, |cov[W 1 t, W j u; P] - cov[W 2 t, W j u; P]| ≤ C * δ t u

end MoT.S03A1A
