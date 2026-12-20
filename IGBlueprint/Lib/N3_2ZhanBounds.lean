import IGBlueprint.Lib.N3_2ZhanEquation

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology

namespace IGBlueprint.Lib.N3_2

def eulerLogDerivative (a q x : ℝ) := deriv (eulerHyp a q) x / eulerHyp a q x

/-- The logarithmic derivative on the subunit interval has the expression
from differentiating the positive Euler integral. -/
theorem eulerLogDerivative_eq {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Ico (0:ℝ) 1) :
    eulerLogDerivative a q x = -q*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x / eulerIntegral a q x := by
  have h0 : 0<eulerIntegral a q 0 := eulerIntegral_pos ha hq (by norm_num)
  have hx' : x∈Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hpos : 0<eulerIntegral a q x := eulerIntegral_pos ha hq ⟨hx.1,hx.2.le⟩
  have hd := ((hasDerivAt_eulerIntegral ha hq hx').div_const (eulerIntegral a q 0)).deriv
  unfold eulerLogDerivative eulerHyp
  rw [hd]
  field_simp [h0.ne',hpos.ne']

/-- Zhan's lower logarithmic derivative bound, from the pointwise Euler
integrand inequality t/(1-xt) ≤ 1/(1-x). -/
theorem eulerLogDerivative_bounds {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Ico (0:ℝ) 1) :
    -q/(1-x)≤eulerLogDerivative a q x ∧ eulerLogDerivative a q x≤0 := by
  have hx' : x∈Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hpos := eulerIntegral_pos ha hq ⟨hx.1,hx.2.le⟩
  have hbase : 0<1-x := sub_pos.mpr hx.2
  let w := eulerWeight a q
  have hm : Measurable w := by change Measurable (fun t : ℝ=>t^(a-1)*(1-t)^q); fun_prop
  have hi := integrable_eulerWeight ha (by linarith : -1<q)
  have hM1 : IntegrableOn (fun t=>w t*t*(1-x*t)^(q-1)) (Ioo (0:ℝ) 1) :=
    integrable_power_moment (hm.mul measurable_id) (integrable_weight_mul_id hm hi) hx'
  have hM0 := integrable_eulerIntegrand ha hq ⟨hx.1,hx.2.le⟩
  have hMnonneg : 0≤eulerMoment (fun t=>w t*t) (q-1) x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt := mul_le_mul_of_nonneg_left ht.2.le hx.1
    have hw : 0≤w t := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    exact mul_nonneg (mul_nonneg hw ht.1.le) (Real.rpow_nonneg (by linarith) _)
  have hbnd : (1-x)*eulerMoment (fun t=>w t*t) (q-1) x≤eulerIntegral a q x := by
    unfold eulerMoment eulerIntegral
    rw [←integral_const_mul]
    apply integral_mono_ae (hM1.const_mul _) hM0
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt := mul_le_mul_of_nonneg_left ht.2.le hx.1
    have hz : 0<1-x*t := by linarith
    have hw : 0≤w t := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    change (1-x)*(w t*t*(1-x*t)^(q-1))≤w t*(1-x*t)^q
    rw [show (1-x*t)^q=(1-x*t)^(q-1)*(1-x*t) by rw [←Real.rpow_add_one hz.ne']; congr 1 <;> ring]
    calc
      (1-x)*(w t*t*(1-x*t)^(q-1)) = (w t*(1-x*t)^(q-1))*((1-x)*t) := by ring
      _ ≤ (w t*(1-x*t)^(q-1))*(1-x*t) := mul_le_mul_of_nonneg_left (by linarith [ht.2])
        (mul_nonneg hw (Real.rpow_nonneg hz.le _))
      _ = w t*((1-x*t)^(q-1)*(1-x*t)) := by ring
  rw [eulerLogDerivative_eq ha hq hx]
  refine ⟨?_,div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hMnonneg) hpos.le⟩
  apply (div_le_div_iff₀ hbase hpos).2
  have h := mul_le_mul_of_nonneg_left hbnd hq.le
  linarith only [h]

end IGBlueprint.Lib.N3_2
