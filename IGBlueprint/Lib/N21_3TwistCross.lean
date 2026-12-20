import IGBlueprint.Lib.N21_3CrossError
import IGBlueprint.Lib.N21_3CenterBr

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem twist_cross_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m₀ m₁ c₀ c₁ n : Ω→ℝ} {w E : ℝ}
    (hw : w≠0)
    (hm₀ : Integrable m₀ μ) (hm₁ : Integrable m₁ μ)
    (hc₀ : Integrable c₀ μ) (hc₁ : Integrable c₁ μ)
    (hn : Measurable n)
    (hTwist : (∫ x,cexp (I*((w*n x:ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))∂μ)=
      (E:ℂ)*∫ x,I*(m₀ x:ℂ)-(w*c₀ x:ℝ)∂μ)
    (hSin : (∫ x,m₀ x*Real.sin (w*n x)∂μ)=0)
    (hCos : (∫ x,c₀ x*Real.cos (w*n x)∂μ)=E*∫ x,c₀ x∂μ) :
    (∫ x,(m₁ x-m₀ x)*(Real.sin (w*n x)/w)∂μ)=
      ∫ x,(c₀ x-c₁ x)*Real.cos (w*n x)∂μ := by
  have hs (m : Ω→ℝ) (h : Integrable m μ) : Integrable (fun x=>m x*Real.sin (w*n x)) μ := by
    refine h.norm.mono' (h.aestronglyMeasurable.mul ((Real.measurable_sin.comp (measurable_const.mul hn)).aestronglyMeasurable)) ?_
    exact ae_of_all _ fun x=>by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hc (c : Ω→ℝ) (h : Integrable c μ) : Integrable (fun x=>c x*Real.cos (w*n x)) μ := by
    refine h.norm.mono' (h.aestronglyMeasurable.mul ((Real.measurable_cos.comp (measurable_const.mul hn)).aestronglyMeasurable)) ?_
    exact ae_of_all _ fun x=>by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hC (m c : Ω→ℝ) (hm : Integrable m μ) (hc : Integrable c μ) :
      Integrable (fun x=>I*(m x:ℂ)-(w*c x:ℝ)) μ := by
    exact ((hm.ofReal.const_mul I).sub ((hc.const_mul w).ofReal))
  have hL : Integrable (fun x=>cexp (I*((w*n x:ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))) μ := by
    refine (hC m₁ c₁ hm₁ hc₁).norm.mono' ?_ (ae_of_all _ fun x=>?_ )
    · exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul hn)))).aestronglyMeasurable.mul (hC m₁ c₁ hm₁ hc₁).aestronglyMeasurable
    · rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_self,Real.exp_zero,one_mul]
  have hR := hC m₀ c₀ hm₀ hc₀
  have he := congrArg Complex.re hTwist
  have hLre : (∫ x,(cexp (I*((w*n x:ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))).re∂μ)=(∫ x,cexp (I*((w*n x:ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))∂μ).re := integral_re hL
  have hRre : (∫ x,(I*(m₀ x:ℂ)-(w*c₀ x:ℝ)).re∂μ)=(∫ x,I*(m₀ x:ℂ)-(w*c₀ x:ℝ)∂μ).re := integral_re hR
  rw [← hLre,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← hRre] at he
  have hP (x : Ω) : (cexp (I*((w*n x:ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))).re=
      -(m₁ x*Real.sin (w*n x))-w*(c₁ x*Real.cos (w*n x)) := by
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    ring
  simp_rw [hP] at he
  have hQ (x : Ω) : (I*(m₀ x:ℂ)-(w*c₀ x:ℝ)).re = -w*c₀ x := by simp [Complex.mul_re]
  simp_rw [hQ] at he
  rw [integral_sub _ ((hc c₁ hc₁).const_mul w),integral_neg,integral_const_mul,integral_const_mul] at he
  · have h1 : (∫ x,m₁ x*(Real.sin (w*n x)/w)∂μ)= (∫ x,m₁ x*Real.sin (w*n x)∂μ)/w := by
      simp_rw [← mul_div_assoc]
      exact integral_div _ _
    have h0 : (∫ x,m₀ x*(Real.sin (w*n x)/w)∂μ)=0 := by
      simp_rw [← mul_div_assoc]
      rw [integral_div,hSin,zero_div]
    simp_rw [sub_mul]
    have hi₁ : Integrable (fun x=>m₁ x*(Real.sin (w*n x)/w)) μ := by simpa only [← mul_div_assoc] using (hs m₁ hm₁).div_const w
    have hi₀ : Integrable (fun x=>m₀ x*(Real.sin (w*n x)/w)) μ := by simpa only [← mul_div_assoc] using (hs m₀ hm₀).div_const w
    rw [integral_sub hi₁ hi₀,h1,h0,sub_zero,
      integral_sub (hc c₀ hc₀) (hc c₁ hc₁),hCos]
    apply (div_eq_iff hw).2
    ring_nf at he ⊢
    linarith
  · exact (hs m₁ hm₁).neg

end IGBlueprint.Lib.N21_3
