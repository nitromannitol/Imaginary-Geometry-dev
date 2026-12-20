import IGBlueprint.Lib.N21_3TwistCross
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3

theorem weighted_setIntegral_eq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g a : Ω→ℂ}
    (hf : Integrable f P) (hg : Integrable g P) (hgm : StronglyMeasurable[m] g)
    (ha : StronglyMeasurable[m] a)
    (haf : Integrable (fun x=>a x*f x) P) (hag : Integrable (fun x=>a x*g x) P)
    (h : ∀ A : Set Ω,MeasurableSet[m] A → (∫ x in A,f x∂P)=∫ x in A,g x∂P)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ x in A,a x*f x∂P)=∫ x in A,a x*g x∂P := by
  have he : g=ᵐ[P] P[f|m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _=>hg.integrableOn) (fun A hA _=>(h A hA).symm) hgm.aestronglyMeasurable
  have hmul := condExp_bilin_of_stronglyMeasurable_left (.mul ℝ ℂ) ha haf hf
  rw [← setIntegral_condExp hm haf hA]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hmul,ae_restrict_of_ae he] with x hx hy
  simpa only [ContinuousLinearMap.mul_apply'] using hx.trans (congrArg (a x * ·) hy.symm)

theorem normalize_twisted_weight {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {L₀ L₁ P₀ P₁ : Ω→ℝ}
    {m₀ m₁ c₀ c₁ : Ω→ℝ} {w d : ℝ}
    (hL₀ : Measurable[m] L₀) (hP₀ : Measurable[m] P₀)
    (hm₀ : Measurable[m] m₀) (hc₀ : Measurable[m] c₀)
    (hL₁ : Measurable[mΩ] L₁) (hP₁ : Measurable[mΩ] P₁) (hm₁ : Measurable[mΩ] m₁) (hc₁ : Measurable[mΩ] c₁)
    (hP : ∀ᵐ x∂P,P₁ x=P₀ x-d)
    {K : ℝ} (hb : ∀ᵐ x∂P,|P₀ x|≤K ∧ |P₁ x|≤K ∧ |m₀ x|≤K ∧ |m₁ x|≤K ∧ |c₀ x|≤K ∧ |c₁ x|≤K)
    (h : ∀ A : Set Ω,MeasurableSet[m] A →
      (∫ x in A,cexp (I*((w*L₁ x:ℝ):ℂ)-((w^2*P₁ x:ℝ):ℂ)/2)*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))∂P)=
      ∫ x in A,cexp (I*((w*L₀ x:ℝ):ℂ)-((w^2*P₀ x:ℝ):ℂ)/2)*(I*(m₀ x:ℂ)-(w*c₀ x:ℝ))∂P)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ x in A,cexp (I*((w*(L₁ x-L₀ x):ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))∂P)=
      ((Real.exp (-(w^2*d)/2):ℝ):ℂ)*∫ x in A,I*(m₀ x:ℂ)-(w*c₀ x:ℝ)∂P := by
  let f (x : Ω) := cexp (I*((w*L₁ x:ℝ):ℂ)-((w^2*P₁ x:ℝ):ℂ)/2)*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))
  let g (x : Ω) := cexp (I*((w*L₀ x:ℝ):ℂ)-((w^2*P₀ x:ℝ):ℂ)/2)*(I*(m₀ x:ℂ)-(w*c₀ x:ℝ))
  let a (x : Ω) := cexp (-I*((w*L₀ x:ℝ):ℂ)+((w^2*P₀ x:ℝ):ℂ)/2)
  have hfm : Measurable[mΩ] f := by unfold f;fun_prop
  have hgm : Measurable[m] g := by unfold g;letI := m;fun_prop
  have ham : Measurable[m] a := by unfold a;letI := m;fun_prop
  have hnorm (l p y c : ℝ) (hp : |p|≤K) (hy : |y|≤K) (hc : |c|≤K) :
      ‖cexp (I*((w*l:ℝ):ℂ)-((w^2*p:ℝ):ℂ)/2)*(I*(y:ℂ)-(w*c:ℝ))‖≤
        Real.exp (w^2*K/2)*(K+|w| *K) := by
    rw [norm_mul,Complex.norm_exp]
    have he : (I*((w*l:ℝ):ℂ)-((w^2*p:ℝ):ℂ)/2).re=-(w^2*p)/2 := by
      have hw : ((w:ℂ)^2).re=w^2 := by rw [← Complex.ofReal_pow];exact Complex.ofReal_re _
      simp [Complex.mul_re,Complex.sub_re,hw];ring
    rw [he]
    have hex : Real.exp (-(w^2*p)/2)≤Real.exp (w^2*K/2) := Real.exp_le_exp.2 (by
      have hh := (neg_le_abs p).trans hp
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg w)])
    have hsum := norm_sub_le (I*(y:ℂ)) ((w*c:ℝ):ℂ)
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul] at hsum
    exact mul_le_mul hex (hsum.trans (add_le_add hy (mul_le_mul_of_nonneg_left hc (abs_nonneg _)))) (norm_nonneg _) (Real.exp_pos _).le
  have hf : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable _ (hb.mono fun x hx=>hnorm _ _ _ _ hx.2.1 hx.2.2.2.1 hx.2.2.2.2.2)
  have hg : Integrable g P := Integrable.of_bound (hgm.mono hm le_rfl).aestronglyMeasurable _ (hb.mono fun x hx=>hnorm _ _ _ _ hx.1 hx.2.2.1 hx.2.2.2.2.1)
  have haB : ∀ᵐ x∂P, ‖a x‖≤Real.exp (w^2*K/2) := by
    filter_upwards [hb] with x hx
    change ‖cexp (-I*((w*L₀ x:ℝ):ℂ)+((w^2*P₀ x:ℝ):ℂ)/2)‖≤_
    rw [Complex.norm_exp,Complex.add_re,Complex.mul_re]
    have he : (-I).re=0 := by simp
    rw [he]
    have hw : ((w:ℂ)^2).re=w^2 := by rw [← Complex.ofReal_pow];exact Complex.ofReal_re _
    simp [hw]
    have hh := (le_abs_self (P₀ x)).trans hx.1
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg w)]
  have haf := hf.bdd_mul (ham.mono hm le_rfl).aestronglyMeasurable haB
  have hag := hg.bdd_mul (ham.mono hm le_rfl).aestronglyMeasurable haB
  have he := weighted_setIntegral_eq (mΩ:=mΩ) (m:=m) hm hf hg hgm.stronglyMeasurable ham.stronglyMeasurable haf hag h hA
  have hLeft : (fun x=>a x*f x)=ᵐ[P] fun x=>((Real.exp (w^2*d/2):ℝ):ℂ)*
      (cexp (I*((w*(L₁ x-L₀ x):ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))) := by
    filter_upwards [hP] with x hx
    unfold a f
    rw [← mul_assoc,← Complex.exp_add,hx,← mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hRight : (fun x=>a x*g x)=fun x=>I*(m₀ x:ℂ)-(w*c₀ x:ℝ) := by
    funext x
    unfold a g
    rw [← mul_assoc,← Complex.exp_add,show -I*((w*L₀ x:ℝ):ℂ)+((w^2*P₀ x:ℝ):ℂ)/2+
      (I*((w*L₀ x:ℝ):ℂ)-((w^2*P₀ x:ℝ):ℂ)/2)=0 by ring,Complex.exp_zero,one_mul]
  rw [integral_congr_ae (ae_restrict_of_ae hLeft),hRight,integral_const_mul] at he
  rw [show -(w^2*d)/2=-(w^2*d/2) by ring,Real.exp_neg,Complex.ofReal_inv,← he]
  rw [← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),one_mul]

end IGBlueprint.Lib.N21_3
