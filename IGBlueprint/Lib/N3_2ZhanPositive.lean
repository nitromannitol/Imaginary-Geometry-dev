import IGBlueprint.Lib.N3_2ZhanSmooth

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N3_2

/-- Integration by parts with the symmetric Euler weight makes the
positive drift explicit, including the factor 1−x. -/
theorem euler_positive_drift_identity {a q x : ℝ} (ha : 0<a) (hq : 0<q)
    (hx : x∈Ico (0:ℝ) 1) :
    a*eulerIntegral a q x-2*q*x*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x =
      q*(1-x)*eulerMoment (eulerWeight (a+1) (q-1)) (q-1) x := by
  let G := fun t : ℝ=>t^a*(1-t)^q*(1-x*t)^q
  let F₀ := fun t : ℝ=>eulerWeight a q t*(1-x*t)^q
  let F₁ := fun t : ℝ=>eulerWeight a q t*t*(1-x*t)^(q-1)
  let F₂ := fun t : ℝ=>eulerWeight (a+1) (q-1) t*(1-x*t)^(q-1)
  let D := fun t : ℝ=>a*F₀ t-2*q*x*F₁ t-q*(1-x)*F₂ t
  have hx' : x∈Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hm (a q : ℝ) : Measurable (eulerWeight a q) := by unfold eulerWeight; fun_prop
  have hi₀ : IntegrableOn F₀ (Ioo (0:ℝ) 1) := integrable_power_moment (hm _ _) (integrable_eulerWeight ha (by linarith)) hx'
  have hi₁ : IntegrableOn F₁ (Ioo (0:ℝ) 1) := integrable_power_moment ((hm _ _).mul measurable_id)
    (integrable_weight_mul_id (hm _ _) (integrable_eulerWeight ha (by linarith))) hx'
  have hi₂ : IntegrableOn F₂ (Ioo (0:ℝ) 1) := integrable_power_moment (hm _ _)
    (integrable_eulerWeight (by linarith : 0<a+1) (by linarith : -1<q-1)) hx'
  have hD : IntegrableOn D (Ioo (0:ℝ) 1) := ((hi₀.const_mul a).sub (hi₁.const_mul (2*q*x))).sub (hi₂.const_mul (q*(1-x)))
  have hbase (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<1-x*t := by
    linarith [mul_le_mul_of_nonneg_left ht.2 hx.1,hx.2]
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) := by
    dsimp [G]
    exact ((continuous_id.continuousOn.rpow_const (fun _ _=>Or.inr ha.le)).mul
      ((continuous_const.sub continuous_id).continuousOn.rpow_const (fun _ _=>Or.inr hq.le))).mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.rpow_const
        (fun t ht=>Or.inl (hbase t ht).ne'))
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
    have hsecond := (Real.hasDerivAt_rpow_const (p:=q) (Or.inl ht1.ne')).comp t hlin
    have hthird := (Real.hasDerivAt_rpow_const (p:=q) (Or.inl hF.ne')).comp t hlin'
    apply ((hfirst.mul hsecond).mul hthird).congr_deriv
    dsimp [D,F₀,F₁,F₂,eulerWeight,Function.comp_def]
    have e₁ : t^a=t^(a-1)*t := by rw [←Real.rpow_add_one ht.1.ne']; congr 1; ring
    have e₂ : (1-t)^q=(1-t)^(q-1)*(1-t) := by rw [←Real.rpow_add_one ht1.ne']; congr 1; ring
    have e₃ : (1-x*t)^q=(1-x*t)^(q-1)*(1-x*t) := by rw [←Real.rpow_add_one hF.ne']; congr 1; ring
    rw [show a+1-1=a by ring]
    simp only [e₁,e₂,e₃]
    ring
  have hi : IntervalIntegrable D volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hD
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1) hGc hderiv hi
  have hG0 : G 0=0 := by simp [G,Real.zero_rpow ha.ne']
  have hG1 : G 1=0 := by simp [G,Real.zero_rpow hq.ne']
  rw [hG0,hG1,sub_zero,intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo] at hzero
  change (∫ t in Ioo (0:ℝ) 1,D t)=0 at hzero
  have hsum : (∫ t in Ioo (0:ℝ) 1,D t)= (∫ t in Ioo (0:ℝ) 1,a*F₀ t-2*q*x*F₁ t)-(∫ t in Ioo (0:ℝ) 1,q*(1-x)*F₂ t) :=
    integral_sub ((hi₀.const_mul a).sub (hi₁.const_mul (2*q*x))) (hi₂.const_mul (q*(1-x)))
  have hdiff : (∫ t in Ioo (0:ℝ) 1,a*F₀ t-2*q*x*F₁ t)=(∫ t in Ioo (0:ℝ) 1,a*F₀ t)-(∫ t in Ioo (0:ℝ) 1,2*q*x*F₁ t) :=
    integral_sub (hi₀.const_mul a) (hi₁.const_mul (2*q*x))
  rw [hsum,hdiff,integral_const_mul,integral_const_mul,integral_const_mul,sub_eq_zero] at hzero
  exact hzero

/-- For nonnegative force the actual intermediate drift coefficient is
nonnegative throughout the collision-free ratio region. This yields
repulsion of both gaps, stronger than the lower bound (3.6). -/
theorem intermediateG_nonneg {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hx : x∈Ico (0:ℝ) 1) : 0 ≤ intermediateG k ρ x := by
  by_cases h : ρ=0
  · simp [intermediateG,h]
  · let a := 2*ρ/k
    let q := 4/k-1
    have ha : 0<a := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<q := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    have hi := eulerIntegral_pos ha hq ⟨hx.1,hx.2.le⟩
    have hI := euler_positive_drift_identity ha hq hx
    have hM : 0≤eulerMoment (eulerWeight (a+1) (q-1)) (q-1) x := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hb : 0≤1-x*t := by linarith [mul_le_mul_of_nonneg_left ht.2.le hx.1,hx.2]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _))
        (Real.rpow_nonneg hb _)
    have hD : 0≤a*eulerIntegral a q x-2*q*x*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x := by
      rw [hI]
      exact mul_nonneg (mul_nonneg hq.le (by linarith [hx.2])) hM
    rw [intermediateG,if_neg h,eulerLogDerivative_eq ha hq hx]
    change 0≤ρ+k*x*(-q*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x/eulerIntegral a q x)
    have hr : ρ=k*a/2 := by dsimp [a]; field_simp [hk.ne']
    rw [hr]
    have he : k*a/2+k*x*(-q*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x/eulerIntegral a q x)=
        k/(2*eulerIntegral a q x)*(a*eulerIntegral a q x-2*q*x*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x) := by
      field_simp [hi.ne']; ring
    rw [he]
    exact mul_nonneg (div_nonneg hk.le (by positivity)) hD

/-- The two positive gaps of the intermediate evolution have repulsive
correction to their ordinary Bessel drift. -/
theorem intermediateJ_nonpos {k ρ X Y : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hX : 0<X) (hXY : X<Y) : intermediateJ k ρ X Y≤0 := by
  have hratio : X/Y∈Ico (0:ℝ) 1 := ⟨div_nonneg hX.le (hX.trans hXY).le,(div_lt_one (hX.trans hXY)).2 hXY⟩
  unfold intermediateJ
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le hX hXY.le)))
    (intermediateG_nonneg hk hk4 hρ hratio)

end IGBlueprint.Lib.N3_2
