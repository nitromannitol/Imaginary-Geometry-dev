import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_3_RealWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def trialDisk : Set ℂ := IGBlueprint.H ∩ ball (0 : ℂ) 3

theorem TrialDisk  :
    IsOpen trialDisk ∧ Convex ℝ trialDisk ∧ Complex.I ∈ trialDisk ∧
    IsCompact (closure trialDisk) ∧
    ∀ x : ℝ, (x : ℂ) ∈ closure trialDisk ↔ x ∈ Icc (-3 : ℝ) 3 := by
  have he : trialDisk = {z : ℂ | 0 < z.im} ∩ ball (0 : ℂ) 3 := rfl
  rw [he]
  have hsub : closure ({z : ℂ | 0 < z.im} ∩ ball (0 : ℂ) 3) ⊆ closedBall (0 : ℂ) 3 :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨(isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball,
    (convex_halfSpace_im_gt 0).inter (convex_ball _ _), ⟨by simp, by simp⟩,
    (isCompact_closedBall (0:ℂ) 3).of_isClosed_subset isClosed_closure hsub, fun x => ⟨?_, ?_⟩⟩
  · intro h
    have := hsub h
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le] at this
    exact this
  · intro h
    have hc : Continuous (fun t : ℝ => ((1-t:ℝ):ℂ) * x + (t:ℂ) * Complex.I) := by fun_prop
    have hlim : Tendsto (fun t : ℝ => ((1-t:ℝ):ℂ) * x + (t:ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 (x:ℂ)) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    refine ⟨?_, ?_⟩
    · show 0 < (((1-t:ℝ):ℂ) * x + (t:ℂ) * Complex.I).im
      simpa [Complex.add_im, Complex.mul_im] using ht.1
    · rw [mem_ball_zero_iff]
      have h1 : ‖((1-t:ℝ):ℂ) * x + (t:ℂ) * Complex.I‖ ≤ (1-t) * |x| + t := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Complex.norm_I, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (sub_pos.2 ht.2), abs_of_pos ht.1, mul_one]
      have hx3 : |x| ≤ 3 := abs_le.2 h
      nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left hx3 (sub_pos.2 ht.2).le]

end IGBlueprint.Lib.N27_1
