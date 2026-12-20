import IGBlueprint.Lib.N29_4ArgIncrement

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4

/-- First-order decomposition of a force mean when its nonmartingale
coordinates are collected in a complex coordinate P and a real term B.
The normalized first sine martingale appears linearly inside the argument. -/
theorem force_arg_chain_increment {P P' : ℂ} {B B' U U' d c : ℝ}
    (hcd : c*d = 1) {δ : ℝ} (hδ : 0 < δ)
    (hz : 0 < (P+(d*U : ℝ)).im) (hz' : 0 < (P'+(d*U' : ℝ)).im)
    (hN : δ ≤ ‖P+(d*U : ℝ)‖)
    (hsmall : 2*‖(P'+(d*U' : ℝ))-(P+(d*U : ℝ))‖ ≤ ‖P+(d*U : ℝ)‖) :
    |(B'-c*(P'+(d*U' : ℝ)).arg)-(B-c*(P+(d*U : ℝ)).arg)-
        (-((P+(d*U : ℝ))⁻¹).im)*(U'-U)| ≤
      |B'-B|+|c| *‖P'-P‖/δ+
        |c| *(2*‖P'-P‖^2+2*d^2*(U'-U)^2)/δ^2 := by
  let z := P+(d*U : ℝ)
  let z' := P'+(d*U' : ℝ)
  have hn : 0 < ‖z‖ := hδ.trans_le hN
  have hz0 : z ≠ 0 := norm_pos_iff.1 hn
  have h := arg_increment_linear hz hz' hsmall
  change |z'.arg-z.arg-((z'-z)/z).im| ≤ ‖z'-z‖^2/‖z‖^2 at h
  have he : ((z'-z)/z).im = ((P'-P)/z).im+d*(U'-U)*(z⁻¹).im := by
    have hh : z'-z = (P'-P)+((d*(U'-U) : ℝ):ℂ) := by dsimp [z,z']; push_cast; ring
    rw [hh,add_div,add_im]
    simp only [div_eq_mul_inv,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
  have hP : |((P'-P)/z).im| ≤ ‖P'-P‖/δ := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hN
  have hN' : ‖z'-z‖ ≤ ‖P'-P‖+|d| *|U'-U| := by
    have hh : z'-z = (P'-P)+((d*(U'-U) : ℝ):ℂ) := by dsimp [z,z']; push_cast; ring
    rw [hh]
    simpa only [norm_real,Real.norm_eq_abs,abs_mul] using norm_add_le (P'-P) ((d*(U'-U) : ℝ):ℂ)
  have hsq : ‖z'-z‖^2 ≤ 2*‖P'-P‖^2+2*d^2*(U'-U)^2 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg _) hN' 2
    have h1 : (|d| *|U'-U|)^2 = d^2*(U'-U)^2 := by rw [mul_pow,sq_abs,sq_abs]
    nlinarith [sq_nonneg (‖P'-P‖-|d| *|U'-U|)]
  have hR : |z'.arg-z.arg-((z'-z)/z).im| ≤
      (2*‖P'-P‖^2+2*d^2*(U'-U)^2)/δ^2 :=
    h.trans ((div_le_div_of_nonneg_right hsq (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hN 2)))
  change |(B'-c*z'.arg)-(B-c*z.arg)-(- (z⁻¹).im)*(U'-U)| ≤ _
  have hE : (B'-c*z'.arg)-(B-c*z.arg)-(- (z⁻¹).im)*(U'-U) =
      (B'-B)+(-c*((P'-P)/z).im)+(-c*(z'.arg-z.arg-((z'-z)/z).im)) := by
    rw [he]
    linear_combination -(U'-U)*(z⁻¹).im * hcd
  rw [hE]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
  rw [abs_mul,abs_neg,abs_mul,abs_neg]
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP (abs_nonneg c)))
    (mul_le_mul_of_nonneg_left hR (abs_nonneg c))).trans_eq (by ring)

end IGBlueprint.Lib.N29_4
