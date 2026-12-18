import InteractingSLE.Spec.Sec2.TerminalCritical

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE InteractingSLE.Sec2

/-- Logarithmic weighting of a decreasing nonnegative spread has a
uniform integral bound. Only the spread primitive relation is needed,
so this estimate also applies to cotangent force velocities. -/
theorem integral_log_spread_le {s t ε M : ℝ} (hst : s ≤ t)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M)
    {D Q d : ℝ → ℝ}
    (hDc : ContinuousOn D (Icc s t)) (hQc : ContinuousOn Q (Icc s t))
    (hdI : IntervalIntegrable d volume s t)
    (hD : ∀ u ∈ Icc s t, D u=D s-∫ v in s..u,d v)
    (hDQ : ∀ u ∈ Icc s t, 0≤D u ∧ D u≤Q u)
    (hQ : ∀ u ∈ Icc s t, ε≤Q u ∧ Q u≤M)
    (hd : ∀ᵐ u ∂volume.restrict (Icc s t), 0≤d u) :
    (∫ u in s..t, |1+Real.log (Q u)| *d u)≤(1+Real.log M)*D s+1 := by
  have hDcu : ContinuousOn D (uIcc s t) := by simpa only [uIcc_of_le hst] using hDc
  have hQcu : ContinuousOn Q (uIcc s t) := by simpa only [uIcc_of_le hst] using hQc
  have hFc : ContinuousOn (fun u => |1+Real.log (Q u)|) (uIcc s t) := by
    refine (continuousOn_const.add (hQcu.log fun u hu => ?_)).abs
    have hh := (hQ u (by simpa only [uIcc_of_le hst] using hu)).1
    exact (hε.trans_le hh).ne'
  have hGc : ContinuousOn (fun u => logCut ε (D u)) (uIcc s t) :=
    (continuous_logCut hε).comp_continuousOn hDcu
  have hI₁ := hdI.continuousOn_mul hFc
  have hI₂ := hdI.continuousOn_mul hGc
  have hae : ∀ᵐ u ∂volume.restrict (Icc s t),
      |1+Real.log (Q u)| *d u≤(1+Real.log M)*d u+logCut ε (D u)*d u := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with u hdu hmem
    have hq := hQ u hmem
    have hqpos := hε.trans_le hq.1
    have hlog₁ := Real.log_le_log hqpos hq.2
    have hlog₂ := neg_log_le_logCut hε hq.1 (hDQ u hmem).2
    have hlog₃ := logCut_nonneg ε (D u)
    have hlog₄ := Real.log_nonneg hM
    have hb : |1+Real.log (Q u)| ≤1+Real.log M+logCut ε (D u) := by
      rw [abs_le]
      exact ⟨by linarith,by linarith⟩
    calc
      _ ≤ (1+Real.log M+logCut ε (D u))*d u := mul_le_mul_of_nonneg_right hb hdu
      _ = _ := by ring
  have hmono := intervalIntegral.integral_mono_ae_restrict hst hI₁
    ((hdI.const_mul _).add hI₂) hae
  rw [intervalIntegral.integral_add (hdI.const_mul _) hI₂,intervalIntegral.integral_const_mul] at hmono
  have hchain : logCutPrim ε (D t)=logCutPrim ε (D s)+
      ∫ u in s..t, ContinuousLinearMap.toSpanSingleton ℝ (logCut ε (D u)) (-d u) := by
    refine Ito.comp_eq_add_integral_of_lipschitz (E := ℝ)
      (fun y => (hasDerivAt_logCutPrim hε y).hasFDerivAt)
      (lipschitzWith_logCutPrim hε hε1)
      (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp (continuous_logCut hε))
      hdI.neg (fun u hu => ?_)
    rw [intervalIntegral.integral_neg]
    have hh := hD u (by simpa only [uIcc_of_le hst] using hu)
    linarith
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at hchain
  have hEq : (∫ u in s..t, -d u*logCut ε (D u))=-(∫ u in s..t, logCut ε (D u)*d u) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [hEq] at hchain
  have hDs := (hDQ s ⟨le_rfl,hst⟩).1
  have hDt := (hDQ t ⟨hst,le_rfl⟩).1
  have hΦs := logCutPrim_le_one hε hε1 (D s)
  have hΦt := logCutPrim_nonneg ε hDt
  have hDtEq := hD t ⟨hst,le_rfl⟩
  have hprod : 0≤(1+Real.log M)*D t := mul_nonneg (by linarith [Real.log_nonneg hM]) hDt
  have hDI : (∫ v in s..t,d v)=D s-D t := by linarith
  rw [hDI,mul_sub] at hmono
  linarith

end IGBlueprint.Lib.N21_1Pair
