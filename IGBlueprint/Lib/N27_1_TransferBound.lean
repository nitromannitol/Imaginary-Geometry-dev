import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import InteractingSLE.GFF.Markov

/-! 27.1: the grounded representative keeps the logarithmic bound at the tip. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem TransferBound {f : ℂ → ℂ} {g m a : ℂ → ℝ} {k : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun z => g (f z) - m (f z)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0))
    (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |m (f z) - chi k * a z| ≤ M) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |g (f z) - chi k * a z| ≤ M := by

  have h0 := h.self_of_nhds
  rw [Complex.ofReal_zero] at h0
  have h1 : ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |g (f z) - m (f z)| < 1 := by
    filter_upwards [h0.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with z hz
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hz
  obtain ⟨M, hM⟩ := hb
  refine ⟨M + 1, ?_⟩
  filter_upwards [h1, hM] with z hz1 hz2
  have e : g (f z) - chi k * a z = (g (f z) - m (f z)) + (m (f z) - chi k * a z) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

end IGBlueprint.Lib.N27_1
