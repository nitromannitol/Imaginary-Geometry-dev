import QuantumZipper.SLE.Defs
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# External results: Beffara, *The dimension of the SLE curves*

Source: V. Beffara, *The dimension of the SLE curves*, arXiv math/0211322v3 (Ann. Probab. 36
(2008), 1421–1452). Page numbers are those printed in the arXiv file (they agree with the PDF page
numbers).

Correspondence of objects (p. 1, (0.1), and p. 2) with Leo's `QuantumZipper` objects, for a
standard Brownian motion `B` (Mathlib `IsBrownianReal`):
* The driving function `√κ B_t` of (0.1) is `QuantumZipper.drive κ B ω t`.
* The trace `γ` is `QuantumZipper.sleTrace κ B ω` (the radial limit of `f̂_t` at `0`; for `κ > 0`
  it is almost surely the continuous trace, Leo `InteractingSLE.ae_isGeneratingTrace_sleTrace`).
* `ℋ = γ([0,∞))` is `sleTrace κ B ω '' Ici 0`.
* `ℍ` is `QuantumZipper.H`, and `α(z₀) = arg z₀ ∈ (0, π)` is `Complex.arg z₀`.
* The event `𝓑(z₀, ε) ∩ ℋ ≠ ∅` (open disk) is `infDist z₀ ℋ < ε`; the two agree since `ℋ` is
  nonempty.

**Already proved by Leo (used directly, not restated).** The upper half of Proposition 4 for
`κ ∈ (0,4)`, with `ε ≤ Im z`, is `QuantumZipper.RS.sleOnePointBound : Blueprint.SLEOnePointBound`
(`Proofs/RS/OnePointFinal.lean`; `sin(arg z) = Im z / |z|`).

**Upper bound in the main theorem.** The bound `dim_H(ℋ ∩ ℍ) ≤ 1 + κ/8` also follows from
Rohde–Schramm Theorem 8.1 (`IGBlueprint.External.RohdeSchramm.box_counting`) by Fatou and countable
stability of `dimH`; the main theorem below is needed for the lower bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.External.Beffara

/-- **Beffara, Theorem**, arXiv math/0211322v3, p. 2. "Let `(K_t)` be an `SLE_κ` in [`ℍ`] with
`κ > 0`, let `γ` be its trace and let `ℋ := γ([0,∞))`. Then, almost surely,
`dim_H(ℋ) = 2 ∧ (1 + κ/8)`." Here `∧` is the minimum. -/
theorem dimH_trace {κ : ℝ} (hκ : 0 < κ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH (sleTrace κ B ω '' Ici 0) = ENNReal.ofReal (min 2 (1 + κ / 8)) := by
  sorry

/-- **Beffara, Proposition 4**, arXiv math/0211322v3, p. 6, case `κ ∈ (0,8)`. "Fix `κ > 0` and
`z₀ ∈ ℍ`; let `γ` be the trace of a chordal `SLE_κ` in `ℍ`, and let `ℋ = γ([0,∞))` [p. 6]. Let
`α(z₀) ∈ (0,π)` be the argument of `z₀`. Then, if `κ ∈ (0,8)`, we have the following estimate:
`P(𝓑(z₀,ε) ∩ ℋ ≠ ∅) ≍ (ε/ℑ(z₀))^{1−κ/8} (sin α(z₀))^{8/κ−1}`."
* `≍` means "the ratio between both sides of the expression is bounded above and below by finite
  positive constants" (p. 4). The proof gives constants "depending only on `κ`" (p. 9), so `c, C`
  are chosen before `z₀`, `ε` and the probability space.
* The proposition states no range for `ε`. The range `ε < ℑ(z₀)/2` is Beffara's own range in
  Corollary 5 (p. 9: `ε < d(z, ∂D)/2`), which restates Proposition 4 in a general domain; for
  `D = ℍ`, `d(z, ∂ℍ) = ℑ z`. This restriction only weakens the statement.
* The second sentence of the proposition (`κ ≥ 8`: probability `1`) is not stated here. -/
theorem one_point {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z ∈ H, ∀ ε : ℝ, 0 < ε → ε < z.im / 2 →
      ENNReal.ofReal (c * (ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) ≤
          P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} ∧
        P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} ≤
          ENNReal.ofReal (C * (ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) := by
  sorry

end IGBlueprint.External.Beffara
