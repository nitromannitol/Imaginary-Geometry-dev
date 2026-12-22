import IGBlueprint.Lib.N27_1_ExtQDisk

/-! Node 27.1, card 173. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open N21_3

theorem tip_im_eq_extQ {e : PlaneRay} {s : ℝ} (he : e.atTip s) (hn : e.η s ≠ 0) :
    Tendsto (fun w => (extQ e s w).im) (𝓝[D] (cis (-e.U s)))
      (𝓝 ((e.tipLog s).im - e.U s)) := by
  have hf := he.1
  have hK : (0 : ℂ) ∈ e.trace s := zero_mem_trace e s
  set ξ := cis (-e.U s) with hξdef
  have hξ : ‖ξ‖ = 1 := by
    show ‖Complex.exp (((-e.U s : ℝ) : ℂ) * Complex.I)‖ = 1
    exact Complex.norm_exp_ofReal_mul_I _
  have hfξ : e.inv s (pt ξ) = pt (e.η s) := by
    have := he.2
    rw [cpt, PlaneRay.w, N29_1.cis_neg_fracTurn] at this
    exact this
  have hξcl : ξ ∈ closure D := by
    show ξ ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ]
  have hptcl : pt ξ ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨ξ, hξcl, rfl⟩
  have hc : ContinuousWithinAt (e.inv s) (closure disc) (pt ξ) := hf.1.2 _ hptcl
  obtain ⟨L, hL, -⟩ := N29_1.tendsto_logAt_diskB hf hK hξ hn hfξ hc
  haveI : (𝓝[D] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξcl
  have htip : (e.tipLog s).im = L.im + e.U s := by
    rw [N29_1.tipLog_eq, ← hξdef, hL.limUnder_eq]
    simp
  rw [htip, add_sub_cancel_right]
  refine ((Complex.continuous_im.tendsto L).comp hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (congrArg Complex.im (ExtQDisk hf hw)).symm

end IGBlueprint.Lib.N27_1
