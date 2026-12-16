import QuantumZipper.SLE.Defs
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# External results: Rohde–Schramm, *Basic properties of SLE*

Source: S. Rohde, O. Schramm, *Basic properties of SLE*, arXiv math/0106036v4 (Ann. of Math. 161
(2005), 883–924). Page numbers below are those printed in the arXiv file (they agree with the
PDF page numbers).

Correspondence of objects (RS §2.1, p. 5, and p. 6 for `f̂_t` and `γ`) with Leo's
`QuantumZipper` objects, for a standard Brownian motion `B` (Mathlib `IsBrownianReal`: the finite
dimensional laws of Brownian motion started from `0`, almost surely continuous paths):
* RS `ξ(t) = √κ B_t` is `QuantumZipper.drive κ B ω t`.
* RS `τ(z)` (`z ∈ ℍ̄ \ {0}`, the first time `0` is a limit point of `g_t(z) − ξ(t)`) is
  `QuantumZipper.swallowTime (drive κ B ω) z` (the supremum of the `T` on which the centered flow
  `g_t(z) − ξ(t)` exists and does not vanish).
* RS `K_t = {z ∈ ℍ̄ : τ(z) ≤ t}` is `{z | 0 ≤ z.im ∧ swallowTime (drive κ B ω) z ≤ ofReal t}`.
  Leo's `fwdHull (drive κ B ω) t` is `K_t ∩ ℍ`.
* RS `f̂_t(w) = g_t⁻¹(w + ξ(t))`, `w ∈ ℍ`, is `QuantumZipper.fwdMapInv (drive κ B ω) t w`
  (the unique `z ∈ ℍ \ K_t` with `g_t(z) − ξ(t) = w`).
* RS `γ(t) = lim_{z → 0, z ∈ ℍ} f̂_t(z)` is `QuantumZipper.sleTrace κ B ω t` (the limit along
  `z = iy`, `y ↓ 0`). For `κ > 0`, almost surely this radial limit exists at every time and is the
  continuous trace (Leo, `InteractingSLE.ae_isGeneratingTrace_sleTrace`), so on that event the two
  agree.

RS Theorem 6.1 (`κ ∈ [0,4]`: the trace is a simple path in `ℍ ∪ {0}`) is not restated here: Leo
proves it for `κ ∈ (0,4]` as `QuantumZipper.RS.rohdeSchrammSimple`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper
open scoped NNReal ENNReal

universe u

namespace IGBlueprint.External.RohdeSchramm

/-- **RS Theorem 5.2 (Hölder continuity)**, arXiv math/0106036v4, p. 21. "For every `κ ≠ 4` there
is some `h(κ) > 0` such that for every bounded set `A ⊂ ℍ` and every `t > 0`, a.s. `f̂_t` is
Hölder continuous with exponent `h(κ)` on `A`, `|f̂_t(z) − f̂_t(z')| ≤ C|z − z'|^{h(κ)}` for all
`z, z' ∈ A`, where `C = C(ω, t, A)` is random and may depend on `t` and `A`."
The range `κ ≥ 0` is the paper's standing range (§2.1, p. 5). The exponent depends on `κ` only,
so it is chosen before the probability space. The clause "Moreover, `lim_{κ↘0} h(κ) = 1/2` and
`lim_{κ↗∞} h(κ) = 1`" is not stated. Objects: `f̂_t = fwdMapInv (drive κ B ω) t`. -/
theorem holder_continuity {κ : ℝ} (hκ : 0 ≤ κ) (hκ4 : κ ≠ 4) :
    ∃ h : ℝ, 0 < h ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
        ∀ A : Set ℂ, A ⊆ H → Bornology.IsBounded A → ∀ t : ℝ, 0 < t →
          ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ z ∈ A, ∀ z' ∈ A,
            ‖fwdMapInv (drive κ B ω) t z - fwdMapInv (drive κ B ω) t z'‖ ≤
              C * ‖z - z'‖ ^ h := by
  sorry

/-- **RS Theorem 6.4, first sentence**, arXiv math/0106036v4, p. 29. "If `κ ∈ (4,8)` and
`z ∈ ℍ̄ \ {0}`, then a.s. `z` is swallowed." By the definition just above it (p. 29), `z ∈ ℍ̄` is
swallowed if `z ∉ γ[0,∞)` but `z ∈ K_t` for some `t ∈ (0,∞)`. Objects: `γ = sleTrace κ B ω`,
and `z ∈ K_t` is `swallowTime (drive κ B ω) z ≤ ofReal t` (with `0 ≤ z.im`, a hypothesis).
The second sentence (`κ ∉ (4,8)`: a.s. no point is swallowed) is not stated. -/
theorem swallowed {κ : ℝ} (hκ : 4 < κ) (hκ8 : κ < 8) {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, z ∉ sleTrace κ B ω '' Ici 0 ∧
      ∃ t : ℝ, 0 < t ∧ swallowTime (drive κ B ω) z ≤ ENNReal.ofReal t := by
  sorry

/-- **RS Lemma 6.5**, arXiv math/0106036v4, p. 29. "Let `z ∈ ℍ̄ \ {0}`. If `κ > 4`, then
`P[τ(z) < ∞] = 1`." Objects: `τ(z) = swallowTime (drive κ B ω) z`. -/
theorem swallowTime_lt_top {κ : ℝ} (hκ : 4 < κ) {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    P {ω | swallowTime (drive κ B ω) z < ⊤} = 1 := by
  sorry

/-- **RS Theorem 8.1**, arXiv math/0106036v4, p. 35. "For every nonempty bounded open set `A`
with `Ā ⊂ ℍ`, `limsup_{ε→0} log E[N(ε, γ[0,∞) ∩ A)] / |log ε| = 1 + κ/8` for `κ < 8` and `= 2`
for `κ ≥ 8`", where (p. 35) `N(ε, S)` is the minimal number of disks of radius `ε` needed to
cover `S`.
* Disks are taken closed. Open disks give the same `limsup`, since `N` for open disks lies
  between `N` for closed disks of radii `ε` and `ε/2`, and `|log(ε/2)| / |log ε| → 1`.
* `E` is the lower Lebesgue integral `∫⁻`, and the quotient is taken in `EReal`, with
  `log : ℝ≥0∞ → EReal`. The paper treats `N` as a random variable.
* The paper assumes `κ ≥ 0` (§2.1). The statement is restricted to `κ > 0`: at `κ = 0`, a set `A`
  away from the imaginary axis gives `N = 0` and `log E[N] = −∞`.
* Objects: `γ = sleTrace κ B ω`. -/
theorem box_counting {κ : ℝ} (hκ : 0 < κ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (A : Set ℂ)
    (hA : A.Nonempty) (hAo : IsOpen A) (hAb : Bornology.IsBounded A) (hAH : closure A ⊆ H) :
    limsup (fun ε : ℝ =>
        ENNReal.log (∫⁻ ω, ((sInf {n : ℕ | ∃ F : Finset ℂ, F.card = n ∧
          sleTrace κ B ω '' Ici 0 ∩ A ⊆ ⋃ c ∈ F, Metric.closedBall c ε} : ℕ) : ℝ≥0∞) ∂P) /
          ((|Real.log ε| : ℝ) : EReal)) (𝓝[>] 0) =
      ((if κ < 8 then 1 + κ / 8 else 2 : ℝ) : EReal) := by
  sorry

/-- **RS Corollary 8.7**, arXiv math/0106036v4, p. 42. "For `κ > 4`, the Hausdorff dimension of
`∂K_1` is a.s. at most `1 + 2/κ`." Objects: `K_1 = {z ∈ ℍ̄ : τ(z) ≤ 1}`, written with
`τ = swallowTime (drive κ B ω)`. RS define `τ` off `0`; here `swallowTime` at `0` is `0` when
`ξ(0) = 0`, so the set also contains `0`, which changes `∂K_1` by at most one point and does not
change its dimension. `∂` is the topological frontier in `ℂ`. -/
theorem dimH_frontier_hull_le {κ : ℝ} (hκ : 4 < κ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH (frontier {z : ℂ | 0 ≤ z.im ∧
      swallowTime (drive κ B ω) z ≤ ENNReal.ofReal 1}) ≤ ENNReal.ofReal (1 + 2 / κ) := by
  sorry

end IGBlueprint.External.RohdeSchramm
