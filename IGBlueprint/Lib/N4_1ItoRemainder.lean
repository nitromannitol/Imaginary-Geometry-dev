import IGBlueprint.Lib.SemimartTaylor

/-! The cubic term only involves the martingale. Every contribution
of the finite-variation part has a factor controlled by its variation. -/
set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N4_1

theorem mixed_cube_le {x m b z l : ℝ} (he : x = m + b)
    (hb : |b| ≤ z) (hl : |b| ≤ l) :
    |x|^3 ≤ 4*(|m|^3 + z^2*l) := by
  have h := (pow_le_pow_left₀ (abs_nonneg x)
    (show |x| ≤ |m|+|b| by rw [he]; exact abs_add_le _ _) 3).trans
      (Semimart.add_cube_le (abs_nonneg m) (abs_nonneg b))
  have h' : |b|^3 ≤ z^2*l := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 2) hl (abs_nonneg _) (sq_nonneg _)
  exact h.trans (by gcongr)

theorem compensated_square_bound {x m b z l H K : ℝ} (he : x = m + b)
    (hh : |H| ≤ K) (hx : |x| ≤ z) (hm : |m| ≤ z) (hl : |b| ≤ l) :
    |H*(x^2 - m^2)| ≤ K*(z+z)*l := by
  rw [sq_sub_sq,show x-m=b by linarith,← mul_assoc,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hh ((abs_add_le x m).trans (add_le_add hx hm))
    (abs_nonneg _) ((abs_nonneg _).trans hh)) hl (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans hh) (add_nonneg ((abs_nonneg _).trans hx)
        ((abs_nonneg _).trans hm)))

/-- Here x,m,b are the driver, martingale and drift increments, p is
the temporal increment at the right observation, j the compensator
increment and a the bracket increment. H is half the second derivative. -/
theorem moving_step_bound {x m b z l D H K C p j a y M : ℝ}
    (hc : 0 ≤ C) (he : x = m+b)
    (hh : |H| ≤ K) (hx : |x| ≤ z) (hm : |m| ≤ z) (hb : |b| ≤ z) (hl : |b| ≤ l)
    (hr : |y-p-D*x-H*x^2| ≤ C*|x|^3)
    (ht : |p + D*b + H*a - j| ≤ z*l) :
    |y-j-((D-2*H*M)*m + H*((M+m)^2-M^2-a))| ≤
      4*C*|m|^3 + (4*C*z^2 + K*(z+z) + z)*l := by
  have h₁ := hr.trans (mul_le_mul_of_nonneg_left (mixed_cube_le he hb hl) hc)
  have h₂ := compensated_square_bound he hh hx hm hl
  rw [show y-j-((D-2*H*M)*m + H*((M+m)^2-M^2-a)) =
      y-p-D*x-H*x^2 + H*(x^2-m^2) + (p + D*b + H*a - j) by rw [he];ring]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) ht).trans_eq ?_)
  ring

end IGBlueprint.Lib.N4_1
