import IGBlueprint.Lib.N27_1_WallEnd
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 207: a full real wall turn gives the receiving height. -/
theorem WallTurn {e : Side} {y k : ℝ} (hy : y ∈ e.ray) (hk : flowing k) {t : ℝ} (ht : |t-y| < |y|/2)
    {m : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hm : Tendsto (fun z => m (f z)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * lam k)))
    (ha : Tendsto a (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * fullTurn))) :
    Tendsto (fun z => m (f z) - chi k * a z) (𝓝[IGBlueprint.H] (t : ℂ))
      (𝓝 ((wallWord k e y).heights k t)) := by
  rw [(WallEnd hy hk ht).2.2.2]
  have h := hm.sub (ha.const_mul (chi k))
  have e1 : e.sign * lam k - chi k * (e.sign * fullTurn) = e.sign * (lam k - period k) := by
    unfold period fullTurn
    ring
  rwa [e1] at h

end IGBlueprint.Lib.N27_1
