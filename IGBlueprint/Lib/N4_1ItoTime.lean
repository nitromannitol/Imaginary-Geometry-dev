import IGBlueprint.Lib.N4_1ItoPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Variation bound for a single time increment. The three densities
are the old capacity clock, the force drift and the bracket. Only
absolute integrability is required. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem abs_weighted_three {a b c x y z e : ℝ} (hx : |x| ≤ e) (hy : |y| ≤ e) (hz : |z| ≤ e) :
    |x*a + y*b + z*c| ≤ e*(|a|+|b|+|c|) := by
  rw [mul_add,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  all_goals rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by assumption) (abs_nonneg _)

theorem temporal_remainder {u v e d h : ℝ} {ρ b a p j : ℝ → ℝ}
    (huv : u ≤ v) (hr : IntervalIntegrable ρ volume u v)
    (hb : IntervalIntegrable b volume u v) (ha : IntervalIntegrable a volume u v)
    (hp : IntervalIntegrable p volume u v) (hj : IntervalIntegrable j volume u v)
    (he : ∀ r ∈ Icc u v, |p r + d*b r + h*a r - j r| ≤ e*(|ρ r|+|b r|+|a r|)) :
    |(∫ r in u..v, p r) + d*(∫ r in u..v, b r) + h*(∫ r in u..v, a r) -
      (∫ r in u..v, j r)| ≤ e*(∫ r in u..v, |ρ r|+|b r|+|a r|) := by
  have ht := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun r => p r + d*b r + h*a r - j r) huv
    (ae_of_all _ fun r h' => by rw [Real.norm_eq_abs];exact he r (Ioc_subset_Icc_self h'))
    (((hr.abs.add hb.abs).add ha.abs).const_mul e)
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub ((hp.add (hb.const_mul d)).add
    (ha.const_mul h)) hj,intervalIntegral.integral_add (hp.add (hb.const_mul d))
    (ha.const_mul h),intervalIntegral.integral_add hp (hb.const_mul d),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at ht
  exact ht

theorem drift_control {u v : ℝ} {ρ b a : ℝ → ℝ}
    (huv : u ≤ v) (hr : IntervalIntegrable ρ volume u v)
    (hb : IntervalIntegrable b volume u v) (ha : IntervalIntegrable a volume u v) :
    |∫ r in u..v, b r| ≤ ∫ r in u..v, |ρ r|+|b r|+|a r| := by
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le huv (ae_of_all _ fun r _ => ?_)
    ((hr.abs.add hb.abs).add ha.abs)
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

end IGBlueprint.Lib.N4_1
