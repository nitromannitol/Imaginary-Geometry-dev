import IGBlueprint.Lib.N27_1_WallStart
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def wallLimit (k : ℝ) (e : Side) (y : ℝ) (f : ℂ → ℂ) (a m : ℂ → ℝ) (t : ℝ) : Prop :=
  t ≠ 0 → t ∉ (wallWord k e y).marks ∧
    Tendsto (fun z => m (f z) - chi k * a z) (𝓝[IGBlueprint.H] (t : ℂ))
      (𝓝 ((wallWord k e y).heights k t))

/-- IG 27.1 card 208: the launch limits are the wall word limits. -/
theorem StartLimit {e : Side} {y k : ℝ} (hy : y ∈ e.ray)
    {f : ℂ → ℂ} {a m : ℂ → ℝ}
    (hl : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 →
      Tendsto (fun z => m (f z) - chi k * a z) (𝓝[IGBlueprint.H] (t : ℂ))
        (𝓝 (if t < 0 then -lam k else lam k))) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), wallLimit k e y f a m t := by
  have hr : (0:ℝ) < |y|/2 := half_pos (abs_pos.2 (wallPoint_ne hy))
  filter_upwards [hl, Metric.ball_mem_nhds (0:ℝ) hr] with t h1 h2
  intro ht
  have hs : |t| < |y|/2 := by simpa [Real.dist_eq] using h2
  have h := WallStart (k := k) hy ht hs
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact h1 ht

end IGBlueprint.Lib.N27_1
