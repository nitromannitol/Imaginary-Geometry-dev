import IGBlueprint.Lib.N76_1CircleRead
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact mass, support and approximate-identity convergence of the
particular smooth radial exponential bump used by the frozen circle
reader. No alternative normalization or subsequence is introduced. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1MollifierMass

open N76_1ReadBasics N76_1CircleRead

theorem scaledBump_nonneg {ε : ℝ} (hε : 0<ε) (z : ℂ) : 0 ≤ scaledBump ε z := by
  unfold scaledBump
  apply div_nonneg
  · split_ifs <;> positivity
  · exact mul_nonneg radial_mollifier_normalizer.le (sq_nonneg ε)

/-- The denominator is precisely the planar integral of the rescaled
radial bump, including the two-dimensional Jacobian. -/
theorem scaledBump_integral {ε : ℝ} (hε : 0<ε) : ∫ z,scaledBump ε z=1 := by
  let f (z : ℂ) := if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0
  have hC : 0<∫ z,f z := radial_mollifier_normalizer
  have he : scaledBump ε = fun z=>f (ε⁻¹ • z)/((∫ w,f w)*ε^2) := by
    funext z
    have hz : z/(ε:ℂ)=ε⁻¹ • z := by rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    simp only [scaledBump,f,hz]
  rw [he,integral_div,Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ) f hε.le,
    Complex.finrank_real_complex,smul_eq_mul,mul_comm (ε^2),div_self (mul_ne_zero hC.ne' (pow_ne_zero _ hε.ne'))]

/-- At every center a continuous function is recovered by the actual
sequence of radial averages. This includes all positive radii once the
corresponding circle field has a continuous version. -/
theorem tendsto_scaledBump_integral {f : ℂ→ℝ} (hf : Continuous f) (z : ℂ) :
    Tendsto (fun n : ℕ=>∫ w,scaledBump ((n:ℝ)+1)⁻¹ w*f (z+w)) atTop (𝓝 (f z)) := by
  let ε (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0<ε n := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1) using 1
    funext n
    simp [ε,Function.comp_apply]
  apply Metric.tendsto_nhds.2
  intro η hη
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.1 hf.continuousAt (η/2) (half_pos hη)
  filter_upwards [hεlim.eventually (Iio_mem_nhds hδ)] with n hn
  let B := scaledBump (ε n)
  have hBc : Continuous B := (scaledBump_smooth _).continuous
  have hBk : HasCompactSupport B := scaledBump_compact (hε n)
  have hBi : Integrable B := hBc.integrable_of_hasCompactSupport hBk
  have hF : Continuous fun w=>B w*f (z+w) := hBc.mul (hf.comp (continuous_const.add continuous_id))
  have hFk : HasCompactSupport (fun w=>B w*f (z+w)) := hBk.mul_right
  have hFi : Integrable (fun w=>B w*f (z+w)) := hF.integrable_of_hasCompactSupport hFk
  have hbound : ∀ w,‖B w*(f (z+w)-f z)‖≤B w*(η/2) := by
    intro w
    have hB0 := scaledBump_nonneg (hε n) w
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hB0]
    by_cases hw : ‖w‖≤ε n
    · have hdist : dist (z+w) z<δ := by rw [dist_eq_norm,add_sub_cancel_left];exact hw.trans_lt hn
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm,Real.norm_eq_abs] using (hclose hdist).le) hB0
    · have hBz : B w=0 := scaledBump_zero (hε n) (lt_of_not_ge hw)
      change B w * ‖f (z+w)-f z‖ ≤ B w*(η/2)
      rw [hBz,zero_mul,zero_mul]
  have hm : ∫ w,B w=1 := scaledBump_integral (hε n)
  have he : (∫ w,B w*f (z+w))-f z = ∫ w,B w*(f (z+w)-f z) := by
    simp_rw [mul_sub]
    rw [integral_sub hFi (hBi.mul_const _),integral_mul_const,hm,one_mul]
  change dist (∫ w,B w*f (z+w)) (f z)<η
  rw [dist_eq_norm,he]
  have hc := norm_integral_le_of_norm_le (hBi.mul_const (η/2)) (ae_of_all _ hbound)
  rw [integral_mul_const,hm,one_mul] at hc
  exact hc.trans_lt (half_lt_self hη)

end IGBlueprint.Lib.N76_1MollifierMass

#print axioms IGBlueprint.Lib.N76_1MollifierMass.scaledBump_integral
#print axioms IGBlueprint.Lib.N76_1MollifierMass.tendsto_scaledBump_integral
