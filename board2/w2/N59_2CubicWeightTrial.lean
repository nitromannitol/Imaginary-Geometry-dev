import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
noncomputable section
open Real Complex
open scoped ComplexInnerProductSpace
namespace IGBlueprint.Lib.N59_2

/-- A cubic isotropic multiplier is controlled by the two pure
third-order directional multipliers and the zeroth-order weight. -/
theorem cubic_weight_le (ξ : ℂ) :
    (1+‖ξ‖^2)^3 ≤ 27*(1+((2*Real.pi)^2*(inner ℝ ξ (1:ℂ))^2)^3+
      ((2*Real.pi)^2*(inner ℝ ξ I)^2)^3) := by
  have hre : inner ℝ ξ (1:ℂ)=ξ.re := by
    rw [real_inner_eq_re_inner ℂ]
    simp [Complex.inner]
  have him : inner ℝ ξ I=ξ.im := by
    rw [real_inner_eq_re_inner ℂ]
    simp [Complex.inner,mul_re]
  rw [hre,him,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  let M := max 1 (max (ξ.re^2) (ξ.im^2))
  have h1 : 1≤M := le_max_left _ _
  have hr : ξ.re^2≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hi : ξ.im^2≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 1+ (ξ.re*ξ.re+ξ.im*ξ.im)≤3*M := by nlinarith
  have h0 : 0≤1+(ξ.re*ξ.re+ξ.im*ξ.im) := by nlinarith [sq_nonneg ξ.re,sq_nonneg ξ.im]
  have hMp : M^3≤1+(ξ.re^2)^3+(ξ.im^2)^3 := by
    dsimp [M]
    rcases le_total 1 (max (ξ.re^2) (ξ.im^2)) with h|h
    · rw [max_eq_right h]
      rcases le_total (ξ.re^2) (ξ.im^2) with h'|h'
      · rw [max_eq_right h']; linarith [pow_nonneg (sq_nonneg ξ.re) 3]
      · rw [max_eq_left h']; linarith [pow_nonneg (sq_nonneg ξ.im) 3]
    · rw [max_eq_left h]; linarith [pow_nonneg (sq_nonneg ξ.re) 3,pow_nonneg (sq_nonneg ξ.im) 3]
  have hp : 1≤(2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hR := pow_le_pow_left₀ (sq_nonneg ξ.re) (le_mul_of_one_le_left (sq_nonneg ξ.re) hp) 3
  have hI := pow_le_pow_left₀ (sq_nonneg ξ.im) (le_mul_of_one_le_left (sq_nonneg ξ.im) hp) 3
  calc
    _ ≤ (3*M)^3 := pow_le_pow_left₀ h0 hM 3
    _ = 27*M^3 := by ring
    _ ≤ _ := by linarith

end IGBlueprint.Lib.N59_2
