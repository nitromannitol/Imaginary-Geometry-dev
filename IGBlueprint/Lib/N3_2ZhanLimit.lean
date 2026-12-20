import IGBlueprint.Lib.N3_2ZhanBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology

namespace IGBlueprint.Lib.N3_2

/-- The fixed integrand for the first derivative is dominated on x∈[0,1]
by an integrable beta weight even when q<1. -/
theorem eulerMoment_uniform_bound {a q x t : ℝ} (hq : 0<q) (hx : x∈Icc (0:ℝ) 1)
    (ht : t∈Ioo (0:ℝ) 1) :
    0≤eulerWeight a q t*t*(1-x*t)^(q-1) ∧
      eulerWeight a q t*t*(1-x*t)^(q-1)≤eulerWeight a (min q (2*q-1)) t := by
  have hxt : 0≤x*t := mul_nonneg hx.1 ht.1.le
  have hxt' : x*t≤t := by simpa using mul_le_mul_of_nonneg_right hx.2 ht.1.le
  have hbase : 0<1-x*t := by linarith [ht.2]
  have ht1 : 0<1-t := by linarith [ht.2]
  have hw : 0≤eulerWeight a q t := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg ht1.le _)
  have hp := Real.rpow_nonneg hbase.le (q-1)
  refine ⟨mul_nonneg (mul_nonneg hw ht.1.le) hp,?_⟩
  by_cases h : 1≤q
  · rw [min_eq_left (by linarith)]
    calc
      eulerWeight a q t*t*(1-x*t)^(q-1) ≤ eulerWeight a q t*t*1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one hbase.le (by linarith) (by linarith)) (mul_nonneg hw ht.1.le)
      _ ≤ eulerWeight a q t := by rw [mul_one]; exact mul_le_of_le_one_right hw ht.2.le
  · rw [min_eq_right (by linarith)]
    have he : eulerWeight a q t*(1-t)^(q-1)=eulerWeight a (2*q-1) t := by
      unfold eulerWeight
      rw [mul_assoc,←Real.rpow_add ht1]
      congr 1 <;> ring
    calc
      eulerWeight a q t*t*(1-x*t)^(q-1) ≤ eulerWeight a q t*t*(1-t)^(q-1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht1 (by linarith) (by linarith)) (mul_nonneg hw ht.1.le)
      _ ≤ eulerWeight a q t*1*(1-t)^(q-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2.le hw) (Real.rpow_nonneg ht1.le _)
      _ = eulerWeight a (2*q-1) t := by rw [mul_one,he]

/-- Continuity of the numerator and denominator of the logarithmic
Euler derivative at the right endpoint, by dominated convergence. -/
theorem euler_endpoint_moments {a q : ℝ} (ha : 0<a) (hq : 0<q) :
    Tendsto (eulerIntegral a q) (𝓝[<] (1:ℝ)) (𝓝 (eulerIntegral a q 1)) ∧
    Tendsto (eulerMoment (fun t=>eulerWeight a q t*t) (q-1)) (𝓝[<] (1:ℝ))
      (𝓝 (eulerMoment (fun t=>eulerWeight a q t*t) (q-1) 1)) := by
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  have hX : ∀ᶠ x in 𝓝[<] (1:ℝ),x∈Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hx'
    exact ⟨hx'.le,hx.le⟩
  have hlim {t p : ℝ} (ht : t∈Ioo (0:ℝ) 1) : Tendsto (fun x : ℝ=>(1-x*t)^p) (𝓝[<] (1:ℝ)) (𝓝 ((1-1*t)^p)) := by
    have hbase : ContinuousAt (fun x : ℝ=>1-x*t) 1 := by fun_prop
    exact ((Real.continuousAt_rpow_const _ p (Or.inl (by nlinarith [ht.2]))).comp hbase).tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence (μ:=ν) (bound:=eulerWeight a q)
    · exact Eventually.of_forall fun x=>(show Measurable (fun t=>eulerWeight a q t*(1-x*t)^q) by unfold eulerWeight; fun_prop).aestronglyMeasurable
    · filter_upwards [hX] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hxt := mul_le_mul_of_nonneg_right hx.2 ht.1.le
      have hw : 0≤eulerWeight a q t := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
      have hbase : 0≤1-x*t := by linarith [ht.2]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (Real.rpow_nonneg hbase _))]
      exact mul_le_of_le_one_right hw (Real.rpow_le_one hbase (by nlinarith [hx.1,ht.1]) hq.le)
    · exact integrable_eulerWeight ha (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact tendsto_const_nhds.mul (hlim ht)
  · apply tendsto_integral_filter_of_dominated_convergence (μ:=ν) (bound:=eulerWeight a (min q (2*q-1)))
    · exact Eventually.of_forall fun x=>(show Measurable (fun t=>eulerWeight a q t*t*(1-x*t)^(q-1)) by unfold eulerWeight; fun_prop).aestronglyMeasurable
    · filter_upwards [hX] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨hp,hb⟩ := eulerMoment_uniform_bound hq hx ht (a:=a)
      rwa [Real.norm_eq_abs,abs_of_nonneg hp]
    · exact integrable_eulerWeight ha (lt_min (by linarith) (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact tendsto_const_nhds.mul (hlim ht)

end IGBlueprint.Lib.N3_2
