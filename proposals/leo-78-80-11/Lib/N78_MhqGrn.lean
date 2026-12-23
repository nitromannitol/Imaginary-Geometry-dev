import IGBlueprint.Lib.N78_MsePts
import IGBlueprint.Lib.N78_MsgAvg
import IGBlueprint.Lib.N21_3GreenRad
import IGBlueprint.Lib.N21_3Avg
import IGBlueprint.Lib.N42_1FinCov
import InteractingSLE.WangWu.GrowthVariance

/-!
# Node 78.1, `flowMean_sq_log`: the Green variance of an average

`green_fall`: cutting the half-plane down to a set which holds a disk of radius `d` around `z` lowers the variance of an average at `z` by at most
`log (2 Im z / d)`. `green_top`: the variance in the half-plane is at most `log (Im z / r)` plus a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal NNReal
open InteractingSLE.GFF (bumpFun bumpFun_eq_zero)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mhq

open IGBlueprint IGBlueprint.Lib.N78_Mse IGBlueprint.Lib.N78_Msg

variable {z : ℂ} {r d : ℝ}

theorem tst_eq (hr : 0 < r) (hB : closedBall z r ⊆ points hWin) : ⇑(tst z r) = av z r := by
  unfold tst
  rw [dite_eq_left (show 0 < r ∧ closedBall z r ⊆ points hWin from ⟨hr, hB⟩)]
  rfl

theorem av_rad (c : Circle) (y : ℂ) : av z r (z + c * y) = av z r (z + y) := by
  have h : ∀ u : ℂ, bumpFun z r (z + u) = LQGMetric.GM.radProf 1 (u / r) := fun u => by
    unfold bumpFun; rw [add_sub_cancel_left]
  unfold av
  rw [h, h]
  congr 1
  simp [LQGMetric.GM.radProf]

/-- The disk of radius `d` at `z`, read as the unit disk. -/
theorem ball_conf (z : ℂ) (hd : 0 < d) : IsConformalBijection (fun w => (w - z) / d) (ball z d) (ball 0 1) := by
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hn : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  refine ⟨(differentiableOn_id.sub_const _).div_const _, fun w hw => ?_, fun a _ b _ h => ?_, fun w hw => ⟨d * w + z, ?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, norm_div, hn, div_lt_one hd]; exact mem_ball_iff_norm.1 hw
  · exact sub_left_injective ((div_left_inj' hd0).1 h)
  · rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, hn]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  · show (d * w + z - z) / d = w
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hd0]

/-- The exact fall from the half-plane to a disk at the centre of the average. -/
theorem ball_fall (hr : 0 < r) (hrd : r < d) (hz : 0 < z.im) (hB : ball z d ⊆ H) :
    greenCov H (tst z r) (tst z r) - greenCov (ball z d) (tst z r) (tst z r) = Real.log (2 * z.im / d) := by
  have hd : 0 < d := hr.trans hrd
  have hcb : closedBall z r ⊆ ball z d := closedBall_subset_ball hrd
  have e := tst_eq hr (hcb.trans hB)
  let U : TopologicalSpace.Opens ℂ := ⟨ball z d, isOpen_ball⟩
  let a : LQGMetric.TestOn U := ⟨tst z r, (tst z r).contDiff, (tst z r).hasCompactSupport, by rw [e]; exact (av_supp hr).trans hcb⟩
  have ha : ⇑a = av z r := e
  have h := N21_3.zeroGFFTestCov_sub_eq_log_confRadius_radial (U := U) hB (ball_conf z hd) (z := z) (by simp) hr.le hcb a
    (fun x => by rw [ha]; exact av_nonneg x) (fun x hx => by rw [ha]; exact av_zero hr (by rw [mem_closedBall, dist_eq_norm]; exact not_le.2 hx))
    (fun c y => by rw [ha]; exact av_rad c y)
  have hder : deriv (fun w => (w - z) / (d : ℂ)) z = 1 / d := by
    have := (((hasDerivAt_id z).sub_const z).div_const (d : ℂ)).deriv
    exact this
  have hn : ‖(1 / d : ℂ)‖ = d⁻¹ := by rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hd.le, one_div]
  have hm : ∫ x, a x = 1 := by rw [ha]; exact av_mass hr
  rw [hm, hder, hn, one_pow, one_mul, Real.log_inv, ← sub_eq_add_neg, ← Real.log_div (by positivity) hd.ne'] at h
  exact h

/-- **Cutting the half-plane down to an open set which holds a disk at `z`.** -/
theorem green_fall {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) (hr : 0 < r) (hrd : r < d) (hB : ball z d ⊆ A) :
    greenCov H (tst z r) (tst z r) - greenCov A (tst z r) (tst z r) ≤ Real.log (2 * z.im / d) := by
  have hz : 0 < z.im := hAH (hB (mem_ball_self (hr.trans hrd)))
  rw [← ball_fall hr hrd hz (hB.trans hAH)]
  have := N42_1Fin.cov_mono isOpen_ball hA hB hAH (tst z r)
  linarith

/-- The constant of the average in the disk of twice its radius. -/
def C1 : ℝ := Mb ^ 2 * π * (π * Real.log 3 + 8 * π)

/-- The disk of twice the radius: a constant. -/
theorem ball_const (hr : 0 < r) (hB : closedBall z r ⊆ points hWin) : greenCov (ball z (2 * r)) (tst z r) (tst z r) ≤ C1 := by
  set o : ℂ := (2 * r : ℝ) * Complex.I with ho
  have oim : o.im = 2 * r := by simp [ho]
  have hbo : ball o (2 * r) ⊆ H := fun w hw => by
    have h1 := (Complex.abs_im_le_norm (w - o)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [Complex.sub_im, oim, abs_lt] at h1
    show 0 < w.im
    linarith [h1.1]
  have hco : closedBall o r ⊆ points hWin := (closedBall_subset_ball (by linarith)).trans hbo
  have eo := tst_eq hr hco
  have h := N21_3.zeroGFFTestCov_translate (ball o (2 * r)) (z - o) (a := av o r) av_cont
  have e1 : (fun w : ℂ => w - (z - o)) ⁻¹' ball o (2 * r) = ball z (2 * r) := by
    ext w; simp only [mem_preimage, mem_ball_iff_norm]; rw [show w - (z - o) - o = w - z by ring]
  have e2 : (fun w : ℂ => av o r (w - (z - o))) = ⇑(tst z r) := by
    rw [tst_eq hr hB]; funext w
    unfold av bumpFun
    rw [show w - (z - o) - o = w - z by ring]
  rw [e1, e2, ← eo] at h
  show QuantumZipper.zeroGFFTestCov _ _ _ ≤ _
  rw [h]
  refine (N42_1Fin.cov_mono isOpen_ball QuantumZipper.isOpen_H hbo subset_rfl (tst o r)).trans ?_
  refine (InteractingSLE.WangWu.zeroGFFTestCov_self_le_of_ball (tst o r) (c := o) hr (B := Mb / r ^ 2) (fun x => ?_) fun x hx => ?_).trans (le_of_eq ?_)
  · rw [eo, abs_of_nonneg (av_nonneg x)]; exact av_le hr x
  · rw [eo]; unfold av
    rw [bumpFun_eq_zero hr (not_lt.1 hx), mul_zero]
  · have : ‖o‖ = 2 * r := by rw [ho, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [this, show (2 * r + r) / r = 3 by field_simp; norm_num, C1]
    field_simp

theorem C1_nonneg : 0 ≤ C1 := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  unfold C1; positivity

/-- **The variance in the half-plane.** -/
theorem green_top (hr : 0 < r) (hrz : 2 * r ≤ z.im) : greenCov H (tst z r) (tst z r) ≤ C1 + Real.log (z.im / r) := by
  have hz : 0 < z.im := by linarith
  have hB : ball z (2 * r) ⊆ H := fun w hw => by
    have h1 := (Complex.abs_im_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [Complex.sub_im, abs_lt] at h1
    show 0 < w.im
    linarith [h1.1]
  have h1 := ball_fall hr (by linarith : r < 2 * r) hz hB
  have h2 := ball_const hr ((closedBall_subset_ball (by linarith : r < 2 * r)).trans hB)
  rw [mul_div_mul_left _ _ two_ne_zero] at h1
  linarith

end IGBlueprint.Lib.N78_Mhq
