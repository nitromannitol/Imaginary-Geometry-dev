import MoT.Anc3Def

/-!
# Words for the existence of the length, the end bands and the circles (text §3.3, Lemma 3.1, second half)

`LipOn2 g A`: the class of covariances `-log|z-w| + g` (`bulkKer g`), `-log|z-w| - log|z-w̄| + g` (`edgeKer g`).
`IsEdgeMoll φ`, `edgeMolDens γ φ`: the averages at an edge with any smooth density `φ` in the upper half of the unit disk.
`AreaEvent`, `EdgeEvent`: what holds for almost every field. `EdgeConv`: the convergence in mean, with a rate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1B

open MoT.Anc

/-- `g` is locally Lipschitz in both variables together: Lipschitz on `K × K` for every compact `K ⊆ A`. -/
def LipOn2 (g : ℂ → ℂ → ℝ) (A : Set ℂ) : Prop :=
  ∀ K ⊆ A, IsCompact K → ∃ L : ℝ, ∀ z ∈ K, ∀ z' ∈ K, ∀ w ∈ K, ∀ w' ∈ K,
    |g z w - g z' w'| ≤ L * (‖z - z'‖ + ‖w - w'‖)

/-- "A smooth probability density, supported [...] compactly in the upper half of the disk for an edge". The text also asks that
`φ` is symmetric in its horizontal coordinate; this is not needed. -/
structure IsEdgeMoll (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  nonneg : ∀ z, 0 ≤ φ z
  mass : ∫ z, φ z = 1
  supp : ∃ δ > 0, ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ < 1

/-- `ε^{k/4} e^{-(k/4) I} exp ((γ/2) (h, φ_{ε,x}))`, `ε = e^{-s}`, `I` the log energy of the even part of `φ`: the density `edgeDens`
with any `φ` in the place of `edgeBump`. (It has a meaning only when the test at `x` stays in `U`.) -/
def edgeMolDens (γ : ℝ) (φ : ℂ → ℝ) {U : Window} (h : Fld U) (s x : ℝ) : ℝ :=
  Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart φ))) * Real.exp (γ / 2 * h (asTest U (atScale φ x s)))

/-- The end bands: the scales at distance at most `M` from `n` or from `2n`. -/
def ends (M n : ℝ) : Set ℝ := Icc (n - M) (n + M) ∪ Icc (2 * n - M) (2 * n + M)

/-- **What holds for almost every field, area.** `lim`: `A_j → qArea γ h` vaguely. `bands`: "the contributions with the same weight
from bands of width `2M` around `n_j, 2n_j` tend locally to zero". `circle`, `dyadic`: the averages over dyadic circles exist, and
the measures DMS (1.1) along dyadic circles have the same limit. -/
structure AreaEvent (γ : ℝ) {U : Window} (h : Fld U) : Prop where
  lim : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)
  bands : ∀ (M : ℝ) (K : Set ℂ), IsCompact K → K ⊆ points U →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens γ h s z)) atTop (𝓝 0)
  circle : ∀ k : ℕ, ∀ᵐ z : ℂ, Metric.closedBall z ((2 : ℝ) ^ k)⁻¹ ⊆ points U →
    Tendsto (fun n => h (circleTest (U := U) z ((2 : ℝ) ^ k)⁻¹ n)) atTop (𝓝 (quantumCircle h z ((2 : ℝ) ^ k)⁻¹))
  dyadic : dyadicVague (points U) (localArea γ h) (qArea γ h)

/-- **What holds for almost every field, length** on the flat edge `J` of `U`. -/
structure EdgeEvent (γ : ℝ) {U : Window} (J : Set ℝ) (h : Fld U) : Prop where
  lim : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)
  bands : ∀ (M : ℝ) (K : Set ℝ), IsCompact K → K ⊆ J →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ x in K, ENNReal.ofReal (edgeDens γ h s x)) atTop (𝓝 0)

/-- The convergence in mean at the edge, with the rate `e^{-β s} = ε^β`, for every average `φ`; so the limit does not depend on `φ`.
This is `S03A1A.AreaConv` (2) for the length. -/
def EdgeConv (γ β : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {U : Window} (J : Set ℝ) (h : Ω → Fld U) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ J →
    Integrable (fun ω => ∫ x, f x ∂edgeLen γ J (h ω)) P ∧
    ∀ φ : ℂ → ℝ, IsEdgeMoll φ → ∃ C s₀ : ℝ, ∀ s, s₀ ≤ s →
      Integrable (fun ω => ∫ x, f x * edgeMolDens γ φ (h ω) s x) P ∧
      ∫ ω, |(∫ x, f x * edgeMolDens γ φ (h ω) s x) - ∫ x, f x ∂edgeLen γ J (h ω)| ∂P ≤ C * Real.exp (-β * s)

end MoT.S03A1B
