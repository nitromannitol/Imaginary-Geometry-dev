import IGBlueprint.Lib.N4_1ItoQuadratic

/-! Linear approximation and the compensated square, with separate
control of the small and uniformly bounded error coefficients. -/
set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N4_1

theorem linear_approximation {g d m h a l K C B : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hh : |h| ≤ K) (hm : |m| ≤ 2*K)
    (hr : |g - (d*m + h*(m^2-a))| ≤ C*|m|^3 + B*l) :
    |g-d*m| ≤ (2*K*C+K+B)*|m|^2 + (2*K*C+K+B)*(l+a) := by
  have hsq : |m^2-a| ≤ |m|^2+a := by
    have he := abs_sub (m^2) a
    rw [abs_of_nonneg ha, abs_of_nonneg (sq_nonneg m)] at he
    rwa [sq_abs]
  have hcube : |m|^3 ≤ 2*K*|m|^2 := by
    rw [pow_succ',pow_two]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  rw [show g-d*m = g-(d*m+h*(m^2-a))+h*(m^2-a) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hr (show |h*(m^2-a)| ≤ K*(|m|^2+a) from ?_)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul hh hsq (abs_nonneg _) hk
  · have h₁ := mul_le_mul_of_nonneg_left hcube hc
    have h₂ := mul_nonneg (show 0 ≤ 2*K*C by positivity) (add_nonneg hl ha)
    have h₃ := mul_nonneg hb (add_nonneg (sq_nonneg |m|) ha)
    have h₄ := mul_nonneg hk hl
    linear_combination h₁ + h₂ + h₃ + h₄

theorem compensated_square_error {g d m h a l K C B e j x F : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hh : |h| ≤ K) (hm : |m| ≤ 2*K) (hd : |d| ≤ K) (hx : |x| ≤ K)
    (hr : |g - (d*m + h*(m^2-a))| ≤ C*|m|^3 + B*l)
    (hf : F = 2*K*C+K+B)
    (he : 0 ≤ e) (hg : |g| ≤ e) (hem : |m| ≤ e)
    (hs : |g - (d*m + h*(m^2-a))| ≤ C*|m|^3 + e*l)
    (hj : |d^2*a-j| ≤ e*a) :
    |(x+g)^2-x^2-j - (2*x*d*m + (2*x*h+d^2)*(m^2-a))| ≤
      (2*K*C+F*(2*K+2*K*F))*|m|^3 +
        (2*K*e + (F*F*e^2+F*(1+K)*e) + e)*(l+a) := by
  have hF : 0 ≤ F := by rw [hf];positivity
  have hlin := linear_approximation hk hc hb hl ha hh hm hr
  rw [← hf] at hlin
  have hsq := square_perturbation hk hF (add_nonneg hl ha) hd hm hg hem hlin
  have hmul : |2*x*(g-(d*m+h*(m^2-a)))| ≤ 2*K*(C*|m|^3+e*l) := by
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hs (abs_nonneg _) (by positivity)
  rw [show (x+g)^2-x^2-j - (2*x*d*m + (2*x*h+d^2)*(m^2-a)) =
    2*x*(g-(d*m+h*(m^2-a))) + (g^2-d^2*m^2) + (d^2*a-j) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hmul hsq)) hj).trans ?_)
  have h₁ := mul_nonneg (show 0 ≤ 2*K*e by positivity) ha
  have h₂ := mul_nonneg he hl
  linear_combination h₁ + h₂

end IGBlueprint.Lib.N4_1
