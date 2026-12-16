import QuantumZipper.SLE.Defs
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# External results: Johansson Viklund–Lawler, *Almost sure multifractal spectrum for the tip of
an SLE curve*

Source: F. Johansson Viklund, G. F. Lawler, arXiv 0911.3983v2. Page numbers are those printed in
the arXiv file (they agree with the PDF page numbers). The text file loses the bars of `Θ̄_β` and
`Θ*_β` (underlined); they were read from the PDF.

Correspondence of objects (p. 8, (2.2)–(2.4); p. 18, §3), for a standard Brownian motion `B`
(Mathlib `IsBrownianReal`):
* The paper's chordal `SLE_κ` is given by `∂_t g_t = a/(g_t − V_t)` with `a = 2/κ` and `V` a
  standard Brownian motion. Leo's flow is `∂_s g_s = 2/(g_s − √κ B_s)`. With `t = κ s`,
  `g^{paper}_t = g^{Leo}_{t/κ}` and `V_t = √κ B_{t/κ}` is a standard Brownian motion, so the paper's
  time `t` is Leo's time `t/κ`.
* `f̂_t(z) = g_t⁻¹(z + V_t)` is `QuantumZipper.fwdMapInv (drive κ B ω) (t/κ) z`, and
  `γ(t) = lim_{y→0+} f̂_t(iy)` is `QuantumZipper.sleTrace κ B ω (t/κ)`.
* `v_t(y) = ∫_0^y |f̂_t'(iu)| du` (p. 8) is a lower Lebesgue integral in `ℝ≥0∞`.
* The sets (p. 13, Definition) are, for `β ≠ 1`, the sets of `t ∈ (0,2]` with (p. 14)
  - `Θ̄_β`: `limsup_{y→0+} log|f̂_t'(iy)| / log(1/y) ≥ β`;
  - `Θ*_β` (underlined): `liminf_{y→0+} log v_t(y) / log(1/y) ≤ β − 1`.
  These are written with `limsup`/`liminf` in `EReal` along `𝓝[>] 0`. The paper's
  reformulation needs `β ≠ 1`, so the statements below assume `β < 1`.
* The special values (p. 18): `ρ(β) = κ/(8(β+1)) · ((κ+4)/κ · (β+1) − 1)²` (3.1),
  `d̂_β = (2 − ρ(β))/2`, `d_β = (2 − ρ(β))/(1 − β)`, `β_# = κ/(κ+4) − 1`,
  `β_* = κ/max{4, κ−4} − 1`, `β_+ = −1 + κ/(12 + κ − 4√(8+κ))` (3.2) and
  `β_− = −1 + κ/(12 + κ + 4√(8+κ))` (3.3). They are written out in each statement.
* `dim_h` is Mathlib's `dimH` (on `ℝ` and on `ℂ`).

Leo's library has no statement of this result (searched: Viklund, multifractal; the only mention
is a cited estimate in a proof comment).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.External.JohanssonViklundLawler

/-- **Johansson Viklund–Lawler, Theorem 3.1, (3.5)**, arXiv 0911.3983v2, p. 19. "For chordal
`SLE_κ`, if `−1 ≤ β ≤ 1`, the following holds with probability one. If `β_# ≤ β ≤ β_+`,
`dim_h(Θ̄_β) = d̂_β`", with `κ > 0` (p. 18, §3). The extra hypothesis `β < 1` and the objects are
explained in the module docstring. -/
theorem dimH_upper_set {κ : ℝ} (hκ : 0 < κ) {β : ℝ} (hβ : -1 ≤ β) (hβ1 : β < 1)
    (hlo : κ / (κ + 4) - 1 ≤ β) (hhi : β ≤ -1 + κ / (12 + κ - 4 * Real.sqrt (8 + κ)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH {t ∈ Ioc (0 : ℝ) 2 |
        (β : EReal) ≤ limsup (fun y : ℝ =>
          ((Real.log ‖deriv (fwdMapInv (drive κ B ω) (t / κ)) (y * Complex.I)‖ /
            Real.log (1 / y) : ℝ) : EReal)) (𝓝[>] 0)} =
      ENNReal.ofReal ((2 - κ / (8 * (β + 1)) * ((κ + 4) / κ * (β + 1) - 1) ^ 2) / 2) := by
  sorry

/-- **Johansson Viklund–Lawler, Theorem 3.1, (3.8)**, arXiv 0911.3983v2, p. 19. "For chordal
`SLE_κ`, if `−1 ≤ β ≤ 1`, the following holds with probability one. If `β_− ≤ β ≤ β_*`,
`dim_h[γ(Θ*_β)] = d_β`", with `κ > 0` (p. 18, §3). The extra hypothesis `β < 1` and the objects
are explained in the module docstring. -/
theorem dimH_trace_lower_set {κ : ℝ} (hκ : 0 < κ) {β : ℝ} (hβ : -1 ≤ β) (hβ1 : β < 1)
    (hlo : -1 + κ / (12 + κ + 4 * Real.sqrt (8 + κ)) ≤ β) (hhi : β ≤ κ / max 4 (κ - 4) - 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH ((fun t => sleTrace κ B ω (t / κ)) '' {t ∈ Ioc (0 : ℝ) 2 |
        liminf (fun y : ℝ =>
          ENNReal.log (∫⁻ u in Ioc 0 y,
              ‖deriv (fwdMapInv (drive κ B ω) (t / κ)) (u * Complex.I)‖ₑ) /
            ((Real.log (1 / y) : ℝ) : EReal)) (𝓝[>] 0) ≤ ((β - 1 : ℝ) : EReal)}) =
      ENNReal.ofReal ((2 - κ / (8 * (β + 1)) * ((κ + 4) / κ * (β + 1) - 1) ^ 2) / (1 - β)) := by
  sorry

end IGBlueprint.External.JohanssonViklundLawler
