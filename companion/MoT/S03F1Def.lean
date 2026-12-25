import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# The free field: kernels, "free on `U`", pins (text §3.2 "The Gaussian normalization")

Words for everything about fields. `IsFree U K P h`: the pairings of the random field `h` with tests of
mass zero are centered Gaussian with covariance `∬ φ K ψ`; nothing is said about the additive constant.
`IsGauss U K P h`: the same with all tests. This is `MoT.IsGaussField` for a random field instead of a
law (`MoT.S03F1.isGauss_iff_law`), and `IsFree ⊤ kerC` is `LQGMetric.IsWholePlaneGFF`
(`S03F1.free_plane_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

/-! ## Kernels -/

/-- The kernel of the whole plane, `-log|z-w|`. -/
def kerC (z w : ℂ) : ℝ := -Real.log ‖z - w‖

/-- The kernel of the half-plane with free boundary, `-log|z-w| - log|z-w̄|`. -/
def kerH (z w : ℂ) : ℝ := -Real.log ‖z - w‖ - Real.log ‖z - star w‖

/-- The kernel of the unit disk with free boundary, `-log|z-w| - log|1-z w̄|`. -/
def kerD (z w : ℂ) : ℝ := -Real.log ‖z - w‖ - Real.log ‖1 - z * star w‖

/-- The three models: plane, half-plane, unit disk, each with its kernel. -/
inductive Model : Window → (ℂ → ℂ → ℝ) → Prop
  | plane : Model ⊤ kerC
  | half : Model hWin kerH
  | disk : Model dWin kerD

/-- The two unbounded models. -/
inductive Flat : Window → (ℂ → ℂ → ℝ) → Prop
  | plane : Flat ⊤ kerC
  | half : Flat hWin kerH

theorem Flat.model {U : Window} {K : ℂ → ℂ → ℝ} (h : Flat U K) : Model U K := by
  cases h
  · exact .plane
  · exact .half

/-- `∬ φ K ψ`. -/
def pair (K : ℂ → ℂ → ℝ) (φ ψ : ℂ → ℝ) : ℝ := ∫ z, ∫ w, K z w * φ z * ψ w

/-! ## Random fields -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- **`h` is free on `U`** with kernel `K`, modulo constants: for tests `φ` of mass zero, `(h, φ)` is
centered Gaussian of variance `∬ φ K φ`. As `h` is linear, this gives the joint law of all these
pairings (`MoT.S03F1.Gau.gaussian`, `MoT.S03F1.Gau.cov`). The additive constant of `h` is arbitrary,
also random. -/
structure IsFree (U : Window) (K : ℂ → ℂ → ℝ) (P : Measure Ω) (h : Ω → Fld U) : Prop where
  prob : IsProbabilityMeasure P
  meas : AEMeasurable h P
  char : ∀ φ : Test U, ∫ z, φ z = 0 →
    ∫ ω, cis (h ω φ) ∂P = charGaussian 0 (pair K φ φ)

/-- `h` is the centered Gaussian field with covariance `K`, on all tests. -/
structure IsGauss (U : Window) (K : ℂ → ℂ → ℝ) (P : Measure Ω) (h : Ω → Fld U) : Prop where
  prob : IsProbabilityMeasure P
  meas : AEMeasurable h P
  char : ∀ φ : Test U, ∫ ω, cis (h ω φ) ∂P = charGaussian 0 (pair K φ φ)

/-! ## Operations -/

/-- `h ∘ f` on `V`, without the term `Q log|f'|`. -/
def comp {U : Window} (V : Window) (f : ℂ → ℂ) (h : Fld U) : Fld V := pullAdd V f (fun _ => 0) h

/-- `h ∘ conj` on `V`. -/
def conjFld {U : Window} (V : Window) (h : Fld U) : Fld V :=
  Classical.epsilon fun k => ∀ φ : Test V, k φ = h (asTest U fun z => φ (star z))

/-- `(h + h ∘ conj)/√2` on `V`. -/
def evenFld {U : Window} (V : Window) (h : Fld U) : Fld V :=
  (√2)⁻¹ • (restrictField V h + conjFld V h)

/-! ## Pins -/

/-- Potential `∫ K(z,w) σ(dw)` of a measure. -/
def pot (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, K z w ∂σ

/-- Potential of a density. -/
def potT (K : ℂ → ℂ → ℝ) (ρ : ℂ → ℝ) (z : ℂ) : ℝ := ∫ w, K z w * ρ w

/-- `K_σ`: "subtract the `σ` average in each variable and add back the double average". -/
def pinKer (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (z w : ℂ) : ℝ :=
  K z w - pot K σ z - pot K σ w + ∫ u, pot K σ u ∂σ

/-- `K_ρ` for a density `ρ`. -/
def pinT (K : ℂ → ℂ → ℝ) (ρ : ℂ → ℝ) (z w : ℂ) : ℝ :=
  K z w - potT K ρ z - potT K ρ w + pair K ρ ρ

/-- Pins of the text: probability measures of bounded support in the closed domain "with continuous
logarithmic potentials". -/
structure IsPin (U : Window) (σ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure σ
  bdd : ∃ R : ℝ, ∀ᵐ w ∂σ, ‖w‖ ≤ R
  mem : ∀ᵐ w ∂σ, w ∈ closure (points U)
  int : ∀ z, Integrable (kerC z) σ
  cont : Continuous (pot kerC σ)

/-- The unit circle law. -/
def circ : Measure ℂ := QuantumZipper.circleUnif 0 1

/-- The unit semicircle law, in the upper half-plane. -/
def semi : Measure ℂ := QuantumZipper.foldedCircle 0 1

/-- `ρ_n` are smooth averages which tend to the pin `σ`: smooth probability densities with supports in
`U` and in one ball, whose potentials tend to the potential of `σ`, uniformly on bounded sets. -/
structure Averages {U : Window} (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (ρ : ℕ → Test U) : Prop where
  nonneg : ∀ n z, 0 ≤ ρ n z
  mass : ∀ n, ∫ z, ρ n z = 1
  bdd : ∃ R : ℝ, ∀ n z, R < ‖z‖ → ρ n z = 0
  lim : ∀ R : ℝ, TendstoUniformlyOn (fun n => potT K (ρ n)) (pot K σ) atTop (Metric.closedBall 0 R)

/-- `X = (h, σ)`: the `L²` limit of the smooth averages `(h, ρ_n)`, for every choice of `ρ_n → σ`.
(`X` may fail to be in `L²`, as the constant of `h` is arbitrary; the differences are.) -/
structure IsMean {U : Window} (K : ℂ → ℂ → ℝ) (P : Measure Ω) (h : Ω → Fld U) (σ : Measure ℂ)
    (X : Ω → ℝ) : Prop where
  meas : AEMeasurable X P
  lim : ∀ ρ : ℕ → Test U, Averages K σ ρ →
    Tendsto (fun n => eLpNorm (fun ω => h ω (ρ n) - X ω) 2 P) atTop (𝓝 0)

end MoT.S03F1
