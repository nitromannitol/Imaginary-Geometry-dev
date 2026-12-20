import IGBlueprint.Couplings
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! At a point that has left both active components, the difference of
the ambient means is zero. The continuous integrated innovation reads
the two corrected restarted means until their common loss time and
retains its value afterwards. No assumption on the trace area is made. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

/-- The corrected actual restart means have a common zero difference at
loss, using their uniform collar estimate and the continuous integrated
innovation across the loss time. -/
theorem lost_mean_zero {q : ℝ} {w v : ℝ → Word} {z y : ℝ → ℂ} {A B D : ℝ → ℝ} {σ T K : ℝ}
    (hσT : σ ≤ T)
    (hlim : Tendsto (fun u => (z u).im) (𝓝[<] σ) (𝓝 0))
    (hbound : ∀ᶠ u in 𝓝[<] σ,
      |((w u).mean q (z u) - chi q * A u) -
        ((v u).mean q (y u) - chi q * B u)| ≤ K * (z u).im)
    (hactive : ∀ᶠ u in 𝓝[<] σ, D u =
      ((w u).mean q (z u) - chi q * A u) -
        ((v u).mean q (y u) - chi q * B u))
    (hcont : ContinuousWithinAt D (Iio σ) σ) (hfrozen : ∀ u ≥ σ, D u = D σ) : D T = 0 := by
  have hDlim : Tendsto D (𝓝[<] σ) (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hlim.const_mul K)
    filter_upwards [hbound,hactive] with u h1 h2
    rw [Real.norm_eq_abs,h2]
    exact h1
  rw [hfrozen T hσT]
  exact tendsto_nhds_unique hcont hDlim

end IGBlueprint.Lib.N4_1
