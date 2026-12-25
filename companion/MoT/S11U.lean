import Mathlib.MeasureTheory.Measure.RegularityCompacts
import MoT.S11UA

/-! # Pieces 11-U (= 9a, uniform shift) and 11-L (transfer of a Borel function)

Text: formula `eq:uniform` in the proof of 9.1 (`paper/parts/12-inward.tex`, line 20), used again in
11.4, 13.2 and 15.3. The distance is `QuantumZipper.TV.tvDist` (supremum over measurable sets, no
factor 2). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper.TV
open scoped ENNReal

namespace MoT.S11U

/-- **11-U, uniform shift** (formula `eq:uniform`). Let `(Z, C)` be random with `C` real, and let `U` be
uniform on `[N, 2N]`, independent of `(Z, C)`. Then the laws of `(Z, U)` and `(Z, U + C)` differ in total
variation by at most `E min(1, |C|/N)`. -/
theorem uniform_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → E} {C U : Ω → ℝ} {N : ℝ} (hN : 0 < N)
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P)
    (hU : pdf.IsUniform U (Icc N (2 * N)) P volume)
    (hind : IndepFun (fun ω => (Z ω, C ω)) U P) :
    tvDist (P.map fun ω => (Z ω, U ω)) (P.map fun ω => (Z ω, U ω + C ω)) ≤
      ∫⁻ ω, min 1 (ENNReal.ofReal (|C ω| / N)) ∂P :=
  uniform_shift' hN hZ hC hU hind

/-- **9a, uniform shift on a product.** For a probability `Λ` on `E` and a measurable `δ : E → ℝ`, with
`b` uniform on `[N, 2N]` and independent, the laws of `(e, b)` and `(e, b + δ e)` differ in total
variation by at most `∫ min(1, |δ|/N) dΛ`. -/
theorem uniform_shift_prod {E : Type*} [MeasurableSpace E] {Λ : Measure E} [IsProbabilityMeasure Λ]
    {δ : E → ℝ} (hδ : Measurable δ) {N : ℝ} (hN : 0 < N) :
    tvDist (Λ.prod (volume[|Icc N (2 * N)]))
        ((Λ.prod (volume[|Icc N (2 * N)])).map fun p => (p.1, p.2 + δ p.1)) ≤
      ∫⁻ e, min 1 (ENNReal.ofReal (|δ e| / N)) ∂Λ :=
  uniform_shift_prod' hδ hN

/-- The bound of `uniform_shift` tends to `0` as `N → ∞`, for every real random variable `C` (no moment). -/
theorem tendsto_uniform_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {C : Ω → ℝ} (hC : AEMeasurable C P) :
    Tendsto (fun N : ℝ => ∫⁻ ω, min 1 (ENNReal.ofReal (|C ω| / N)) ∂P) atTop (𝓝 0) :=
  tendsto_uniform_bound' hC

end MoT.S11U
