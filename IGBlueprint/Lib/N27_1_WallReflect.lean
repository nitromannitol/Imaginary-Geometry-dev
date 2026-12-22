import IGBlueprint.Lib.N27_1_WallDisk
import IGBlueprint.Lib.N25_6LaunchReflection
import IGBlueprint.Lib.N25_6ArbitraryAimedPhase

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6 N21_3

/-- Reflection of the reciprocal wall coordinate across the real segment (27.1, card 215). -/
theorem WallReflect {b : PlaneRay} {s : ℝ} {f : ℂ → ℂ}
    (hb : reciprocalDisk (b.trace s) s (b.inv s))
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (b.exterior s))
    (hp : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∃ q ∈ b.trace s,
      Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) :
    ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 r) ∧
      EqOn G (b.jCoord s ∘ f) (ball 0 r ∩ IGBlueprint.H) ∧
      (∀ w ∈ ball 0 r, w.im = 0 → ‖G w‖ = 1) ∧
      ∃ d : ℝ, 0 < d ∧ deriv G 0 = (d : ℂ) * Complex.I * G 0 := by
  obtain ⟨r, hr, hp'⟩ := Metric.eventually_nhds_iff.1 hp
  obtain ⟨h1, h2, h3, h4⟩ := WallDisk hb hd hi hm
  refine ⟨r, hr, N25_6.round_launch_reflection hr (h1.mono inter_subset_right)
    (h2.mono inter_subset_right) (h4.mono_left inter_subset_right) (fun z hz => h3 z hz.2) ?_⟩
  intro t ht
  have htr : dist t 0 < r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht
  obtain ⟨q, hq, hlim⟩ := hp' htr
  refine N25_6.reciprocal_norm_limit (e := b) (s := s) hb (f := f) (y := pt q)
    (mem_image_of_mem pt hq) ?_ ((OnePoint.continuous_coe.tendsto q).comp hlim)
  filter_upwards [self_mem_nhdsWithin] with w hw using hm hw

end IGBlueprint.Lib.N27_1
