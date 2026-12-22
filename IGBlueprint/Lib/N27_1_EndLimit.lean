import IGBlueprint.Lib.N27_1_WallEnd
import IGBlueprint.Lib.N27_1_WallTurn
import IGBlueprint.Lib.N27_1_StartLimit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 209: the receiving limits are the wall word limits. -/
theorem EndLimit {e : Side} {y k : ℝ} (hy : y ∈ e.ray)
    {f : ℂ → ℂ} {a m : ℂ → ℝ} (hk : flowing k)
    (hm : ∀ᶠ t : ℝ in 𝓝 y, Tendsto (fun z => m (f z)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * lam k)))
    (ha : ∀ᶠ t : ℝ in 𝓝 y, Tendsto a (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * fullTurn))) :
    ∀ᶠ t : ℝ in 𝓝 y, wallLimit k e y f a m t := by
  have hr : (0:ℝ) < |y|/2 := half_pos (abs_pos.2 (wallPoint_ne hy))
  filter_upwards [hm, ha, Metric.ball_mem_nhds y hr] with t h1 h2 h3
  intro _
  have ht : |t-y| < |y|/2 := by simpa [Real.dist_eq] using h3
  exact ⟨(WallEnd hy hk ht).2.1, WallTurn hy hk ht h1 h2⟩

end IGBlueprint.Lib.N27_1
