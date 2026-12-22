import IGBlueprint.Lib.N25_6SeparatedBankLimit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6 N21_3

/-- A function continuous on a disk gives the boundary limits of its restriction. -/
theorem roundLimit_at {α : Type*} [TopologicalSpace α] {G g : ℂ → α} {r : ℝ}
    (hc : ContinuousOn G (ball 0 r)) (he : EqOn G g (ball 0 r ∩ IGBlueprint.H)) {t : ℝ}
    (ht : |t| < r) : Tendsto g (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (G t)) := by
  have htm : (t : ℂ) ∈ ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
  have h1 : Tendsto G (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (G t)) :=
    (hc.continuousAt (isOpen_ball.mem_nhds htm)).tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htm)]
    with z hz hb
  exact he ⟨hb, hz⟩

/-- Boundary limits from a continuous reflection (27.1, card 216). -/
theorem RoundLimit {G g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn G (ball 0 r)) (he : EqOn G g (ball 0 r ∩ IGBlueprint.H)) {t : ℝ} (ht : |t| < r) :
    Tendsto g (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (G t)) := by
  exact roundLimit_at hc he ht

end IGBlueprint.Lib.N27_1
