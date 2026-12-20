import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Quadratic expansion for the compensated observable. The increment
g is close to d times the martingale increment m up to a quadratic
term and the increment r of an increasing control. -/
set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N4_1

theorem square_perturbation {g d m r e F K : ℝ}
    (hk : 0 ≤ K) (hf : 0 ≤ F) (hr : 0 ≤ r)
    (hd : |d| ≤ K) (hm : |m| ≤ 2*K) (hg : |g| ≤ e) (he : |m| ≤ e)
    (h : |g - d*m| ≤ F*|m|^2 + F*r) :
    |g^2 - d^2*m^2| ≤ F*(2*K+2*K*F)*|m|^3 + (F*F*e^2+F*(1+K)*e)*r := by
  have hd' : |d*m| ≤ K*|m| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have h₂ : |m|^2 ≤ 2*K*|m| := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hplus : |g+d*m| ≤ (2*K+2*K*F)*|m| + F*r := by
    have hp := (abs_add_le (g-d*m) (2*(d*m))).trans
      (add_le_add h (show |2*(d*m)| ≤ 2*(K*|m|) by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left hd' (by norm_num)))
    rw [show g-d*m+2*(d*m)=g+d*m by ring] at hp
    exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_left h₂ hf])
  have hsmall : |g+d*m| ≤ (1+K)*e := by
    refine (abs_add_le _ _).trans ((add_le_add hg
      (hd'.trans (mul_le_mul_of_nonneg_left he hk))).trans_eq ?_)
    ring
  rw [← mul_pow,sq_sub_sq,abs_mul,mul_comm]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
  rw [add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hplus (by positivity : 0 ≤ F*|m|^2))
    (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ F*r))).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he 2)
    (show 0 ≤ F*F*r by positivity)
  linear_combination h₃

end IGBlueprint.Lib.N4_1
