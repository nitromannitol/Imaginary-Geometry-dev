import IGBlueprint.Lib.N27_1_RoundLimit
import IGBlueprint.Lib.N25_6ReciprocalTail
import IGBlueprint.Lib.N29_1B

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6 N21_3

/-- The reflected coordinate takes the driver value at an accessed tip (27.1, card 217). -/
theorem DriverAccess {b : PlaneRay} {s : ℝ} {f : ℂ → ℂ} {T : ℝ}
    (hg : b.geometricTo T) (hu : Continuous b.U) (hs : s < T)
    (hext : ∀ t ∈ Ioo s T, b.η t ∈ b.exterior s)
    {w : ℝ → ℂ} (hw : Tendsto w (𝓝[>] s) (𝓝[IGBlueprint.H] (0 : ℂ)))
    (hpos : ∀ᶠ t in 𝓝[>] s, f (w t) = b.η t)
    {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn G (ball 0 r)) (he : EqOn G (b.jCoord s ∘ f) (ball 0 r ∩ IGBlueprint.H)) :
    G 0 = cis (-(b.U s)) := by
  have h0 := roundLimit_at hc he (t := 0) (by simpa using hr)
  rw [Complex.ofReal_zero] at h0
  have h1 : Tendsto (b.jCoord s ∘ b.η) (𝓝[>] s) (𝓝 (G 0)) := by
    refine (h0.comp hw).congr' ?_
    filter_upwards [hpos] with t ht
    simp only [Function.comp_apply, ht]
  have h2 := N25_6.reciprocal_tip_launch_limit hg hu hs hext
  rw [tendsto_nhds_unique h1 h2]
  exact N29_1.cis_neg_fracTurn (b.U s)

end IGBlueprint.Lib.N27_1
