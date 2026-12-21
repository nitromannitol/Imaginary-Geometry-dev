import IGBlueprint.Lib.N21_3GaussianError

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

/-- A twisted characteristic product identifies the real quadratic
increment up to a summable cubic-mesh error. -/
theorem cross_increment_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) {m c n : Ω→ℝ}
    (hm : Measurable m) (hc : Measurable c) (hn : Measurable n)
    {d M D w : ℝ} (hd : 0≤d) (hM : 0≤M) (hD : 0≤D) (hw : w≠0)
    (hG : P.map n=gaussianReal 0 d.toNNReal)
    (hmb : ∀ᵐ x∂P.restrict A,|m x|≤M)
    (hcb : ∀ᵐ x∂P.restrict A,|c x|≤D*d)
    (hEq : (∫ x in A,m x*(Real.sin (w*n x)/w)∂P)=∫ x in A,c x*Real.cos (w*n x)∂P) :
    |(∫ x in A,m x*n x∂P)-(∫ x in A,c x∂P)|≤
      (M*w^2/6*(∫ y,|y|^3∂gaussianReal 0 1)+D*|w| *(∫ y,|y|^1∂gaussianReal 0 1))*(Real.sqrt d)^3 := by
  let μ := P.restrict A
  obtain ⟨hN1,hI1⟩ := brownian_increment_abs_moment hn hd hG 1
  obtain ⟨hN3,hI3⟩ := brownian_increment_abs_moment hn hd hG 3
  have hn1 : Integrable n μ := (integrable_norm_iff hn.aestronglyMeasurable).1 (by simpa [Real.norm_eq_abs] using hN1.restrict)
  have hmI : Integrable m μ := Integrable.of_bound hm.aestronglyMeasurable M (hmb.mono fun x hx=>by simpa [Real.norm_eq_abs] using hx)
  have hcI : Integrable c μ := Integrable.of_bound hc.aestronglyMeasurable (D*d) (hcb.mono fun x hx=>by simpa [Real.norm_eq_abs] using hx)
  have hmN : Integrable (fun x=>m x*n x) μ := by
    refine (hn1.norm.const_mul M).mono' (hm.mul hn).aestronglyMeasurable ?_
    filter_upwards [hmb] with x hx
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hms : Integrable (fun x=>m x*(Real.sin (w*n x)/w)) μ := by
    refine Integrable.of_bound (hm.mul ((Real.measurable_sin.comp (measurable_const.mul hn)).div_const w)).aestronglyMeasurable (M/|w|) ?_
    filter_upwards [hmb] with x hx
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul hx (Real.abs_sin_le_one _) (abs_nonneg _) hM).trans_eq (mul_one _)) (abs_nonneg _)
  have hcc : Integrable (fun x=>c x*Real.cos (w*n x)) μ := by
    refine Integrable.of_bound (hc.mul (Real.measurable_cos.comp (measurable_const.mul hn))).aestronglyMeasurable (D*d) ?_
    filter_upwards [hcb] with x hx
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul hx (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg hD hd)).trans_eq (mul_one _)
  have h1 : |∫ x in A,m x*n x-m x*(Real.sin (w*n x)/w)∂P|≤
      M*w^2/6 * ∫ x,|n x|^3∂P := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hDom : Integrable (fun x=>M*w^2/6*|n x|^3) P := hN3.const_mul _
    refine (integral_mono_ae (hmN.sub hms).norm hDom.restrict ?_).trans ?_
    · filter_upwards [hmb] with x hx
      change ‖m x*n x-m x*(Real.sin (w*n x)/w)‖≤_
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm]
      have h := mul_le_mul hx (abs_sin_div_sub_le w (n x) hw) (abs_nonneg _) hM
      exact h.trans_eq (by ring)
    · rw [← integral_const_mul]
      exact setIntegral_le_integral hDom (ae_of_all _ fun x=>by positivity)
  have h2 : |∫ x in A,c x*Real.cos (w*n x)-c x∂P|≤
      D*d*|w| * ∫ x,|n x|^1∂P := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hDom : Integrable (fun x=>D*d*|w| * |n x|^1) P := hN1.const_mul _
    refine (integral_mono_ae (hcc.sub hcI).norm hDom.restrict ?_).trans ?_
    · filter_upwards [hcb] with x hx
      change ‖c x*Real.cos (w*n x)-c x‖≤_
      rw [show c x*Real.cos (w*n x)-c x=c x*(Real.cos (w*n x)-1) by ring,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,pow_one]
      have h := mul_le_mul hx (abs_cos_sub_one_le w (n x)) (abs_nonneg _) (mul_nonneg hD hd)
      exact h.trans_eq (by ring)
    · rw [← integral_const_mul]
      exact setIntegral_le_integral hDom (ae_of_all _ fun x=>by positivity)
  change |(∫ x,m x*n x∂μ)-(∫ x,c x∂μ)|≤_
  rw [show (∫ x,m x*n x∂μ)-(∫ x,c x∂μ)=
    ((∫ x,m x*n x∂μ)-(∫ x,m x*(Real.sin (w*n x)/w)∂μ))+
    ((∫ x,c x*Real.cos (w*n x)∂μ)-(∫ x,c x∂μ)) by rw [hEq];ring]
  rw [← integral_sub hmN hms,← integral_sub hcc hcI]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [hI1,hI3,pow_one]
  have hd' : d*Real.sqrt d=(Real.sqrt d)^3 := by rw [pow_succ,Real.sq_sqrt hd]
  calc _ = M*w^2/6*((Real.sqrt d)^3 * ∫ y,|y|^3∂gaussianReal 0 1)+D*|w| *(d*Real.sqrt d)*(∫ y,|y|∂gaussianReal 0 1) := by ring
       _ = _ := by rw [hd'];ring

end IGBlueprint.Lib.N21_3
