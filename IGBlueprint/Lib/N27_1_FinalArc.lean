import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N25_1Replay
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 220: local injectivity of the ray on a final closed interval. -/
theorem FinalArc {a : PlaneRay} {T : ℝ} (hc : ContinuousOn a.tipLog (Iic T))
    (hi : InjOn a.tipLog (Iic T)) (he : ∀ t ≤ T, Complex.exp (a.tipLog t) = a.η t) :
    ∃ u < T, InjOn a.η (Icc u T) := by
  have h1 : ContinuousWithinAt (fun t => |(a.tipLog t - a.tipLog T).im|) (Iic T) T :=
    (Complex.continuous_im.continuousAt.comp_continuousWithinAt
      ((hc T self_mem_Iic).sub continuousWithinAt_const)).abs
  have h2 : ∀ᶠ t in 𝓝[Iic T] T, |(a.tipLog t - a.tipLog T).im| < π :=
    h1.eventually (gt_mem_nhds (show |(a.tipLog T - a.tipLog T).im| < π by simp [Real.pi_pos]))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨T - r/2, by linarith, fun s hs t ht hst => ?_⟩
  have key : ∀ t ∈ Icc (T-r/2) T,
      Complex.log (Complex.exp (a.tipLog t - a.tipLog T)) = a.tipLog t - a.tipLog T := by
    intro t ht
    have h3 : |(a.tipLog t - a.tipLog T).im| < π := h
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2], ht.2⟩
    have h4 := abs_lt.1 h3
    exact Complex.log_exp h4.1 h4.2.le
  have h5 : a.tipLog s - a.tipLog T = a.tipLog t - a.tipLog T := by
    rw [← key s hs, ← key t ht, Complex.exp_sub, Complex.exp_sub, he s hs.2, he t ht.2, hst]
  exact hi hs.2 ht.2 (sub_left_inj.1 h5)

end IGBlueprint.Lib.N27_1
