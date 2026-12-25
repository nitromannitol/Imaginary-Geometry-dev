import IGBlueprint.S76QuantumData
import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# Quantum area and quantum boundary length (text §3.3 "Ordinary area and length", Lemma 3.1; DMS (1.1), (1.2))

The text takes "one Borel choice made from the distribution on the open domain": smooth averages at
scale `ε = e^{-s}` instead of circles, multiplied by the constant that makes the limit the one of the
circle averages, then the mean over `n < s < 2n`, and the vague limit `n → ∞`. The averaging over the
scale is what lets the rule commute with all conformal charts at once.

The text passes to "one deterministic subsequence `n_j ≥ 2^j`"; here `n_j = 2^j`. That the limit exists
almost surely along this sequence is an open obligation (`SrfOpen.lean`, `GEN.ae_wedge_area_length`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- The smooth radial density on the disk of radius `1/2` (text: "a smooth probability density,
supported compactly in the open unit disk (radial)"). -/
def bulkBump (z : ℂ) : ℝ := radialMollifier (2 * z) / ∫ w : ℂ, radialMollifier (2 * w)

/-- The same around `i/2` with radius `1/4` (text: "or compactly in the upper half of the disk for an
edge", "symmetric in its horizontal coordinate"). -/
def edgeBump (z : ℂ) : ℝ :=
  radialMollifier (4 * (z - Complex.I / 2)) / ∫ w : ℂ, radialMollifier (4 * (w - Complex.I / 2))

/-- `I_φ`: "the double integral of `-log|x-y|` for the corresponding probability". -/
def logEnergy (ρ : ℂ → ℝ) : ℝ := ∫ z, ∫ w, -Real.log ‖z - w‖ * ρ z * ρ w

/-- "Use its even symmetrization when computing log energy." -/
def evenPart (ρ : ℂ → ℝ) (z : ℂ) : ℝ := (ρ z + ρ (star z)) / 2

/-- The density `ρ` moved to `x` at scale `e^{-s}`. -/
def atScale (ρ : ℂ → ℝ) (x : ℂ) (s : ℝ) (w : ℂ) : ℝ :=
  Real.exp s ^ 2 * ρ ((Real.exp s : ℂ) * (w - x))

/-- `ε^{k/2} exp (γ h_ε(z)) · exp (-k I/2)` with `ε = e^{-s}`: DMS (1.1), with the constant of the
text. It is zero where the disk of radius `ε` leaves the domain. -/
def areaDens (γ : ℝ) {U : Window} (h : Fld U) (s : ℝ) (z : ℂ) : ℝ :=
  if Metric.closedBall z (Real.exp (-s)) ⊆ points U then
    Real.exp (-(γ ^ 2 / 2) * (s + logEnergy bulkBump)) *
      Real.exp (γ * h (asTest U (atScale bulkBump z s)))
  else 0

/-- `ε^{k/4} exp ((γ/2) h_ε(x)) · exp (-(k/4) I)` with `ε = e^{-s}`: DMS (1.2). -/
def lenDens (γ : ℝ) (h : HField) (s x : ℝ) : ℝ :=
  Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * h (asTest hWin (atScale edgeBump x s)))

/-- "Average the approximants over `n < s < 2n` with weight `1/n`." -/
def areaApp (γ : ℝ) {U : Window} (h : Fld U) (n : ℕ) : Measure ℂ :=
  (volume.restrict (points U)).withDensity fun z =>
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), areaDens γ h s z)

def lenApp (γ : ℝ) (h : HField) (n : ℕ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x)

/-- "Along one deterministic subsequence `n_j ≥ 2^j`." -/
def areaSeq (γ : ℝ) {U : Window} (h : Fld U) (j : ℕ) : Measure ℂ := areaApp γ h (2 ^ j)
def lenSeq (γ : ℝ) (h : HField) (j : ℕ) : Measure ℝ := lenApp γ h (2 ^ j)

/-- **Quantum area** `μ_h` on the open set `U`: the vague limit, if it exists, else `0`. -/
def qArea (γ : ℝ) {U : Window} (h : Fld U) : Measure ℂ :=
  if H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ then H.choose else 0

/-- Quantum length `ν_h` on the open part `I` of the real line, for a field on `ℍ`. -/
def qLenOn (γ : ℝ) (I : Set ℝ) (h : HField) : Measure ℝ :=
  if H : ∃ ν, QuantumZipper.IsVagueLimitOnR I (lenSeq γ h) ν then H.choose else 0

/-- **Quantum boundary length** of `(ℍ, h, 0, ∞)`: on the two open rays, no mass at the mark `0`
(text §4, "We extend by zero mass at the insertion"). -/
def qLen (γ : ℝ) (h : HField) : Measure ℝ := qLenOn γ {0}ᶜ h

/-- Area of `(ℂ, h, 0, ∞)`, read on the punctured plane (text, Lemma 3.3: "the input is the marked
punctured-plane area"). -/
def planeArea (γ : ℝ) (h : PlaneField) : Measure ℂ := qArea γ (restrictField deletedPlane h)

/-- Length on one bank, as a function of the distance to the opening mark in the chart. Text §3: "A
bank means one of the two oriented boundary intervals between the marks, read from opening to
terminal mark. For `ℍ` with `0, ∞` the left bank is the negative ray." -/
def bankLen (γ : ℝ) (h : HField) (s : Side) : Measure ℝ :=
  ((qLen γ h).map fun x => s.sign * x).restrict (Ioi 0)

/-- Total length of a bank. -/
def bankTotal (γ : ℝ) (h : HField) (s : Side) : ℝ≥0∞ := bankLen γ h s univ

theorem qArea_eq {γ : ℝ} {U : Window} {h : Fld U} {μ : Measure ℂ}
    (H : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ) :
    QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h) := by
  have he : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ := ⟨μ, H⟩
  unfold qArea
  rw [dite_eq_left he]
  exact he.choose_spec

theorem bankTotal_eq (γ : ℝ) (h : HField) (s : Side) : bankTotal γ h s = qLen γ h s.ray := by
  have hm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  unfold bankTotal bankLen
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.map_apply hm measurableSet_Ioi]
  rfl

end MoT
