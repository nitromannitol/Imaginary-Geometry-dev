import IGBlueprint.Lib.N3_2ZhanLimit

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology

namespace IGBlueprint.Lib.N3_2

/-- The endpoint beta recurrence gives the exact ratio of the two
Euler moments at x=1. -/
theorem euler_endpoint_identity {a q : ℝ} (ha : 0<a) (hq : 0<q) :
    2*q*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) 1 = a*eulerIntegral a q 1 := by
  let G := fun t : ℝ=>t^a*(1-t)^(2*q)
  let F₀ := eulerWeight a (2*q)
  let F₁ := eulerWeight (a+1) (2*q-1)
  let D := fun t : ℝ=>a*F₀ t-2*q*F₁ t
  have hi₀ : IntegrableOn F₀ (Ioo (0:ℝ) 1) := integrable_eulerWeight ha (by linarith)
  have hi₁ : IntegrableOn F₁ (Ioo (0:ℝ) 1) := integrable_eulerWeight (by linarith) (by linarith)
  have hD : IntegrableOn D (Ioo (0:ℝ) 1) := (hi₀.const_mul a).sub (hi₁.const_mul (2*q))
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) := by
    change ContinuousOn (fun t : ℝ=>t^a*(1-t)^(2*q)) _
    exact (continuous_id.continuousOn.rpow_const (fun _ _=>Or.inr ha.le)).mul
      ((continuous_const.sub continuous_id).continuousOn.rpow_const (fun _ _=>Or.inr (by linarith)))
  have hderiv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt G (D t) t := by
    have ht1 : 0<1-t := by linarith [ht.2]
    have hfirst := Real.hasDerivAt_rpow_const (p:=a) (Or.inl (ht.1.ne'))
    have hlin : HasDerivAt (fun t : ℝ=>1-t) (-1) t := by
      change HasDerivAt ((fun _ : ℝ=>1)-id) (-1) t
      simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
    have hsecond := (Real.hasDerivAt_rpow_const (p:=2*q) (Or.inl ht1.ne')).comp t hlin
    have h := hfirst.mul hsecond
    apply h.congr_deriv
    dsimp [D,F₀,F₁,eulerWeight,Function.comp_def]
    rw [show a+1-1=a by ring]
    ring
  have hi : IntervalIntegrable D volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hD
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1) hGc hderiv hi
  have hG0 : G 0=0 := by simp [G,Real.zero_rpow ha.ne']
  have hG1 : G 1=0 := by simp [G,Real.zero_rpow (show 2*q≠0 by linarith)]
  rw [hG0,hG1,sub_zero,intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo] at hzero
  have hdiff : (∫ t in Ioo (0:ℝ) 1,D t) =
      (∫ t in Ioo (0:ℝ) 1,a*F₀ t)-(∫ t in Ioo (0:ℝ) 1,2*q*F₁ t) := integral_sub (hi₀.const_mul a) (hi₁.const_mul (2*q))
  have hzero' := hdiff.symm.trans hzero
  rw [integral_const_mul,integral_const_mul,sub_eq_zero] at hzero'
  have he₀ : (∫ t in Ioo (0:ℝ) 1,F₀ t)=eulerIntegral a q 1 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change t^(a-1)*(1-t)^(2*q)=t^(a-1)*(1-t)^q*(1-1*t)^q
    rw [one_mul,mul_assoc,←Real.rpow_add (by linarith [ht.2] : 0<1-t)]
    congr 1 <;> ring
  have he₁ : (∫ t in Ioo (0:ℝ) 1,F₁ t)=eulerMoment (fun t=>eulerWeight a q t*t) (q-1) 1 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change t^(a+1-1)*(1-t)^(2*q-1)=t^(a-1)*(1-t)^q*t*(1-1*t)^(q-1)
    rw [show a+1-1=a by ring,one_mul,show 2*q-1=q+(q-1) by ring,Real.rpow_add (by linarith [ht.2] : 0<1-t),
      show t^a=t^(a-1)*t by rw [←Real.rpow_add_one ht.1.ne']; congr 1 <;> ring]
    ring
  rw [he₀,he₁] at hzero'
  exact hzero'.symm

/-- Exact finite limit of the logarithmic derivative at x=1 (Zhan Lemma 3.1). -/
theorem eulerLogDerivative_limit {a q : ℝ} (ha : 0<a) (hq : 0<q) :
    Tendsto (eulerLogDerivative a q) (𝓝[<] (1:ℝ)) (𝓝 (-a/2)) := by
  obtain ⟨h₀,h₁⟩ := euler_endpoint_moments ha hq
  have hpos := eulerIntegral_pos ha hq (show (1:ℝ)∈Icc 0 1 by norm_num)
  have he : -q*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) 1/eulerIntegral a q 1 = -a/2 := by
    apply (div_eq_iff hpos.ne').2
    have h := euler_endpoint_identity ha hq
    linarith only [h]
  have hc : Tendsto (fun _ : ℝ=>-q) (𝓝[<] (1:ℝ)) (𝓝 (-q)) := tendsto_const_nhds
  have h := (hc.mul h₁).div h₀ hpos.ne'
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hx'
  exact (eulerLogDerivative_eq ha hq ⟨hx'.le,hx⟩).symm

end IGBlueprint.Lib.N3_2
