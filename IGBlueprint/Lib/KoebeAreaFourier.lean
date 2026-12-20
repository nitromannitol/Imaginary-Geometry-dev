import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle

/-! Cauchy's formula identifies the Taylor coefficients with the Fourier modes of the
restriction of a holomorphic function to a circle. -/

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory Complex
open scoped Real Topology

namespace IGBlueprint.Lib.KoebeAreaFourier

private theorem exp_mode {n : ℕ} (θ : ℝ) :
    fourier (-(n : ℤ)) (θ : AddCircle (2 * Real.pi)) =
      ((Complex.exp ((θ : ℂ) * Complex.I)) ^ n)⁻¹ := by
  rw [fourier_coe_apply, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hπ]

/-- The (n)-th nonnegative Fourier mode on a circle is the Taylor coefficient at the
center multiplied by the radius to the power (n). -/
theorem fourierCoeffOn_circleMap {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball (0 : ℂ) r)) (n : ℕ) :
    fourierCoeffOn (show (0 : ℝ) < 2 * Real.pi from by positivity)
      (fun θ => f (circleMap 0 r θ)) (n : ℤ) =
      (r : ℂ) ^ n * (iteratedDeriv n f 0 / (n.factorial : ℂ)) := by
  have hp : 0 < (2 * Real.pi : ℝ) := by positivity
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  let J := ∫ θ in (0 : ℝ)..2 * Real.pi,
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ n)⁻¹ * f (circleMap 0 r θ)
  have hC := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  have hs := congrArg (fun z : ℂ => (r : ℂ) ^ n * z) hC
  change (r : ℂ) ^ n * _ = (r : ℂ) ^ n * _ at hs
  rw [circleIntegral, ← intervalIntegral.integral_const_mul] at hs
  have heq (θ : ℝ) :
      (r : ℂ) ^ n * (deriv (circleMap 0 r) θ •
        ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • f (circleMap 0 r θ))) =
      Complex.I * (((Complex.exp ((θ : ℂ) * Complex.I)) ^ n)⁻¹ * f (circleMap 0 r θ)) := by
    simp only [deriv_circleMap, sub_zero, smul_eq_mul, circleMap_zero, mul_pow, pow_succ]
    field_simp [hr0, Complex.exp_ne_zero]
  simp_rw [heq, intervalIntegral.integral_const_mul, smul_eq_mul] at hs
  change Complex.I * J = _ at hs
  have hscaled : J = (r : ℂ) ^ n * (2 * (Real.pi : ℂ) / (n.factorial : ℂ)) *
      iteratedDeriv n f 0 := by
    apply (mul_right_inj' Complex.I_ne_zero).mp
    calc
      Complex.I * J = _ := hs
      _ = _ := by ring
  rw [fourierCoeffOn_eq_integral _ _ hp, sub_zero]
  simp_rw [exp_mode, smul_eq_mul]
  change (1 / (2 * Real.pi)) • J = _
  rw [hscaled, Complex.real_smul]
  push_cast
  field_simp [hπ, hn0]

end IGBlueprint.Lib.KoebeAreaFourier
