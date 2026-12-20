import IGBlueprint.Lib.N3_2ZhanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology

namespace IGBlueprint.Lib.N3_2

theorem integrable_power_moment {g : ℝ→ℝ} (hg : Measurable g)
    (hi : IntegrableOn g (Ioo (0:ℝ) 1)) {p x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    IntegrableOn (fun t=>g t*(1-x*t)^p) (Ioo (0:ℝ) 1) := by
  let δ := 1-|x|
  have hδ : 0<δ := sub_pos.mpr (abs_lt.2 hx)
  let C := max (δ^p) ((2:ℝ)^p)
  apply (hi.norm.const_mul C).mono'
  · exact (show Measurable (fun t=>g t*(1-x*t)^p) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hxt : |x*t|≤|x| := by rw [abs_mul,abs_of_nonneg ht.1.le]; exact mul_le_of_le_one_right (abs_nonneg _) ht.2.le
  have hbase : 1-x*t∈Icc δ 2 := ⟨by dsimp [δ]; linarith [le_abs_self (x*t)],by linarith [neg_abs_le (x*t),(abs_lt.2 hx).le]⟩
  have hp := power_bounds_on_Icc hδ hbase (p:=p)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp.1,Real.norm_eq_abs (g t)]
  exact (mul_le_mul_of_nonneg_left hp.2 (abs_nonneg (g t))).trans_eq (mul_comm _ _)

theorem integrable_weight_mul_id {g : ℝ→ℝ} (hg : Measurable g)
    (hi : IntegrableOn g (Ioo (0:ℝ) 1)) : IntegrableOn (fun t=>g t*t) (Ioo (0:ℝ) 1) := by
  apply hi.norm.mono'
  · exact (hg.mul measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1.le]
  exact mul_le_of_le_one_right (abs_nonneg _) ht.2.le

/-- The real Euler solution satisfies the Gauss equation. Its integral
identity is the zero boundary term of the beta weight times a linear
factor, with no power-series convergence argument required. -/
theorem euler_moment_equation {a q x : ℝ} (ha : 0<a) (hq : 0<q)
    (hx : x∈Ioo (-1:ℝ) 1) :
    x*(1-x)*(q-1)*eulerMoment (fun t=>eulerWeight a q t*t*t) (q-2) x -
      (a+q+1-(a-q+1)*x)*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x +
      a*eulerIntegral a q x=0 := by
  let w := eulerWeight a q
  let G := fun t : ℝ=>t^a*(1-t)^(q+1)*(1-x*t)^(q-1)
  let D := fun t : ℝ=>x*(1-x)*(q-1)*(w t*t*t*(1-x*t)^(q-2)) -
      (a+q+1-(a-q+1)*x)*(w t*t*(1-x*t)^(q-1)) + a*(w t*(1-x*t)^q)
  have hw : Measurable w := by
    change Measurable (fun t : ℝ=>t^(a-1)*(1-t)^q)
    fun_prop
  have hwi : IntegrableOn w (Ioo (0:ℝ) 1) := integrable_eulerWeight ha (by linarith)
  have hw1 := integrable_weight_mul_id hw hwi
  have hw2 := integrable_weight_mul_id (hw.mul measurable_id) hw1
  have i0 := integrable_power_moment hw hwi (p:=q) hx
  have i1 : IntegrableOn (fun t=>w t*t*(1-x*t)^(q-1)) (Ioo (0:ℝ) 1) :=
    integrable_power_moment (hw.mul measurable_id) hw1 (p:=q-1) hx
  have i2 : IntegrableOn (fun t=>w t*t*t*(1-x*t)^(q-2)) (Ioo (0:ℝ) 1) :=
    integrable_power_moment ((hw.mul measurable_id).mul measurable_id) hw2 (p:=q-2) hx
  have hDInt : IntegrableOn D (Ioo (0:ℝ) 1) :=
    ((i2.const_mul (x*(1-x)*(q-1))).sub (i1.const_mul (a+q+1-(a-q+1)*x))).add (i0.const_mul a)
  have hbase (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<1-x*t := by
    by_cases hx0 : 0≤x
    · linarith [mul_le_mul_of_nonneg_left ht.2 hx0,hx.2]
    · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx0) ht.1]
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) := by
    dsimp [G]
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact continuous_id.continuousOn.rpow_const (fun t ht=>Or.inr ha.le)
      · exact (continuous_const.sub continuous_id).continuousOn.rpow_const (fun t ht=>Or.inr (by linarith))
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.rpow_const
        (fun t ht=>Or.inl (hbase t ht).ne')
  have hderiv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt G (D t) t := by
    have ht1 : 0<1-t := by linarith [ht.2]
    have hF := hbase t (Ioo_subset_Icc_self ht)
    have hfirst := Real.hasDerivAt_rpow_const (p:=a) (Or.inl ht.1.ne')
    have hlin : HasDerivAt (fun t : ℝ=>1-t) (-1) t := by
      change HasDerivAt ((fun _ : ℝ=>1)-id) (-1) t
      simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
    have hlin' : HasDerivAt (fun t : ℝ=>1-x*t) (-x) t := by
      change HasDerivAt ((fun _ : ℝ=>1)-fun t=>x*t) (-x) t
      simpa using (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul x)
    have hsecond := (Real.hasDerivAt_rpow_const (p:=q+1) (Or.inl ht1.ne')).comp t hlin
    have hthird := (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hF.ne')).comp t hlin'
    have h := (hfirst.mul hsecond).mul hthird
    apply h.congr_deriv
    dsimp [D,w,eulerWeight,Function.comp_def]
    have e₁ : t^a=t^(a-1)*t := by rw [←Real.rpow_add_one ht.1.ne']; congr 1 <;> ring
    have e₂ : (1-t)^(q+1)=(1-t)^q*(1-t) := Real.rpow_add_one ht1.ne' q
    have e₃ : (1-x*t)^(q-1)=(1-x*t)^(q-2)*(1-x*t) := by rw [←Real.rpow_add_one hF.ne']; congr 1 <;> ring
    have e₄ : (1-x*t)^q=(1-x*t)^(q-2)*(1-x*t)*(1-x*t) := by
      rw [←Real.rpow_add_one hF.ne',←Real.rpow_add_one hF.ne']
      congr 1 <;> ring
    rw [show q+1-1=q by ring,show q-1-1=q-2 by ring,e₁,e₂,e₄,e₃]
    ring
  have hi : IntervalIntegrable D volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hDInt
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1) hGc hderiv hi
  have hG0 : G 0=0 := by simp [G,Real.zero_rpow ha.ne']
  have hG1 : G 1=0 := by simp [G,Real.zero_rpow (show q+1≠0 by linarith)]
  rw [hG0,hG1,sub_zero,intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo] at hzero
  change (∫ t in Ioo (0:ℝ) 1,D t)=0 at hzero
  let F₂ := fun t : ℝ=>x*(1-x)*(q-1)*(w t*t*t*(1-x*t)^(q-2))
  let F₁ := fun t : ℝ=>(a+q+1-(a-q+1)*x)*(w t*t*(1-x*t)^(q-1))
  let F₀ := fun t : ℝ=>a*(w t*(1-x*t)^q)
  have h₂ : IntegrableOn F₂ (Ioo (0:ℝ) 1) := i2.const_mul _
  have h₁ : IntegrableOn F₁ (Ioo (0:ℝ) 1) := i1.const_mul _
  have h₀ : IntegrableOn F₀ (Ioo (0:ℝ) 1) := i0.const_mul _
  have hsum : (∫ t in Ioo (0:ℝ) 1,F₂ t-F₁ t+F₀ t) =
      (∫ t in Ioo (0:ℝ) 1,F₂ t-F₁ t)+(∫ t in Ioo (0:ℝ) 1,F₀ t) :=
    integral_add (h₂.sub h₁) h₀
  have hdiff : (∫ t in Ioo (0:ℝ) 1,F₂ t-F₁ t) =
      (∫ t in Ioo (0:ℝ) 1,F₂ t)-(∫ t in Ioo (0:ℝ) 1,F₁ t) := integral_sub h₂ h₁
  have hzero' := hsum.symm.trans hzero
  rw [hdiff] at hzero'
  have he₂ : (∫ t in Ioo (0:ℝ) 1,F₂ t)=x*(1-x)*(q-1)*eulerMoment (fun t=>w t*t*t) (q-2) x :=
    integral_const_mul _ _
  have he₁ : (∫ t in Ioo (0:ℝ) 1,F₁ t)=(a+q+1-(a-q+1)*x)*eulerMoment (fun t=>w t*t) (q-1) x :=
    integral_const_mul _ _
  have he₀ : (∫ t in Ioo (0:ℝ) 1,F₀ t)=a*eulerIntegral a q x := integral_const_mul _ _
  rw [he₂,he₁,he₀] at hzero'
  exact hzero'

end IGBlueprint.Lib.N3_2
