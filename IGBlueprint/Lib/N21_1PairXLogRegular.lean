import InteractingSLE.Spec.Sec2.CriticalAux

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

/-- The regularized entropy derivative below its cutoff differs from
the derivative at the cutoff by at most one on the nonnegative axis. -/
theorem abs_xlogxReg'_max_le {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    |xlogxReg' ε x| ≤ |1+Real.log (max x ε)|+1 := by
  by_cases h : ε ≤ x
  · rw [xlogxReg'_eq hε h,max_eq_left h]
    linarith
  · have hxε := le_of_not_ge h
    have he : (∫ y in ε..x, xlogxReg'' ε y)=(x-ε)*ε⁻¹ := by
      calc
        _ = ∫ y in ε..x,(ε:ℝ)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_ge hxε] at hy
          simp only [xlogxReg'',max_eq_right hy.2]
        _ = _ := by simp only [intervalIntegral.integral_const,smul_eq_mul]
    rw [xlogxReg',he,max_eq_right hxε]
    have hd : |(x-ε)*ε⁻¹| ≤1 := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.2 hε.le),abs_of_nonpos (sub_nonpos.2 hxε)]
      calc
        -(x-ε)*ε⁻¹ ≤ ε*ε⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hε.le)
        _ = 1 := mul_inv_cancel₀ hε.ne'
    exact (abs_add_le _ _).trans (add_le_add le_rfl hd)

/-- The regularized entropy is uniformly bounded all the way down to
zero. No lower gap localization is necessary for its Itô identity. -/
theorem abs_xlogxReg_nonneg_le {ε M x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 1 ≤ M) (hx : 0 ≤ x) (hxM : x ≤ M) :
    |xlogxReg ε x| ≤M*Real.log M+4 := by
  by_cases h : ε ≤ x
  · have hh : |xlogxReg ε x|≤M*Real.log M+1 := by
      rw [xlogxReg_eq hε h]
      exact abs_mul_log_le hM (hε.trans_le h) hxM
    exact hh.trans (by linarith)
  · have hxε := le_of_not_ge h
    have hlog := abs_mul_log_le (M := 1) le_rfl hε hε1
    simp only [Real.log_one,mul_zero,zero_add] at hlog
    have hbound (y : ℝ) (hy : y∈Icc x ε) : |xlogxReg' ε y| ≤|1+Real.log ε|+1 := by
      simpa only [max_eq_right hy.2] using abs_xlogxReg'_max_le hε (hx.trans hy.1)
    have hI := (continuous_xlogxReg' hε).intervalIntegrable (μ := volume) x ε
    have hInt : |∫ y in ε..x, xlogxReg' ε y| ≤(ε-x)*(|1+Real.log ε|+1) := by
      rw [intervalIntegral.integral_symm,abs_neg]
      refine (intervalIntegral.abs_integral_le_integral_abs hxε).trans ?_
      have hh := intervalIntegral.integral_mono_on hxε hI.abs intervalIntegrable_const hbound
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
    have hfactor : (ε-x)*(|1+Real.log ε|+1)≤3 := by
      have h0 : 0≤|1+Real.log ε|+1 := by positivity
      have ha := mul_le_mul_of_nonneg_right (show ε-x ≤ ε by linarith) h0
      have hb := mul_le_mul_of_nonneg_left (abs_add_le (1:ℝ) (Real.log ε)) hε.le
      rw [abs_one] at hb
      have hc : ε*|Real.log ε| ≤1 := by simpa only [abs_mul,abs_of_nonneg hε.le] using hlog
      nlinarith
    have hsum := (abs_add_le (ε*Real.log ε) (∫ y in ε..x, xlogxReg' ε y)).trans
      (add_le_add hlog (hInt.trans hfactor))
    have hm : 0≤M*Real.log M := mul_nonneg (by linarith) (Real.log_nonneg hM)
    unfold xlogxReg
    linarith

end IGBlueprint.Lib.N21_1Pair
