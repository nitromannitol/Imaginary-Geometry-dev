import IGBlueprint.Lib.LbMeanB

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N35_2
open IGBlueprint.Lib.LbMean

/-- The reflected subcritical Lyapunov derivative grows at most as
the inverse power of the last gap at the lower colliding endpoint. -/
theorem reflected_lyapunov_derivative_bound {p l y : ℝ} (hp : 0 < p)
    (hy : 0 < y) (hyπ : y ≤ 2*π) :
    |ψF (-l) (-p) (2*π-y)| ≤ (2*Real.exp (2*π*|l|)*(2*π)^p)*y^(-p) := by
  have hπ : 0 < (2*π:ℝ) := by positivity
  have hv : 0 ≤ 2*π-y := sub_nonneg.2 hyπ
  have hcos : Real.cos ((2*π-y)/4) = Real.sin (y/4) := by
    rw [show (2*π-y)/4 = π/2-y/4 by ring,Real.cos_pi_div_two_sub]
  have hsin : y/(2*π) ≤ Real.sin (y/4) := by
    have h := Real.mul_le_sin (x := y/4) (by positivity) (by linarith)
    convert h using 1
    field_simp [Real.pi_ne_zero]
    ring
  have hfrac : 0 < y/(2*π) := div_pos hy hπ
  have hfrac1 : y/(2*π) ≤ 1 := (div_le_one hπ).2 hyπ
  have hpower : Real.cos ((2*π-y)/4)^(-p) ≤ (y/(2*π))^(-p) := by
    rw [hcos]
    exact Real.rpow_le_rpow_of_nonpos hfrac hsin (neg_nonpos.2 hp.le)
  have hcos0 : 0 ≤ Real.cos ((2*π-y)/4)^(-p) :=
    Real.rpow_nonneg (by rw [hcos]; exact hfrac.le.trans hsin) _
  have hpow1 : 1 ≤ (y/(2*π))^(-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hfrac hfrac1 (neg_nonpos.2 hp.le)
  have h₁ : |pP (-p) (2*π-y)| ≤ 2*(y/(2*π))^(-p) := by
    unfold pP
    calc _ ≤ |Real.sin ((2*π-y)/4)*Real.cos ((2*π-y)/4)^(-p)|+|Real.sin ((2*π-y)/2)/4| :=
           abs_sub _ _
         _ ≤ _ := by
           rw [abs_mul,abs_of_nonneg hcos0,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
           have h₁ := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one ((2*π-y)/4)) hcos0
           have h₂ := div_le_div_of_nonneg_right (Real.abs_sin_le_one ((2*π-y)/2)) (by norm_num : (0:ℝ) ≤ 4)
           linarith
  have h₂ : Real.exp (-l*(2*π-y)) ≤ Real.exp (2*π*|l|) := by
    apply Real.exp_le_exp.2
    calc -l*(2*π-y) ≤ |l| *(2*π-y) := mul_le_mul_of_nonneg_right (neg_le_abs _) hv
         _ ≤ 2*π*|l| := by nlinarith [abs_nonneg l]
  have hpow : (y/(2*π))^(-p) = (2*π)^p*y^(-p) := by
    rw [Real.div_rpow hy.le hπ.le,Real.rpow_neg hπ.le]
    simp [div_eq_mul_inv,mul_comm]
  unfold ψF
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (2*π*|l|)*(2*(y/(2*π))^(-p)) :=
    mul_le_mul h₂ h₁ (abs_nonneg _) (Real.exp_pos _).le
  _ = _ := by rw [hpow]; ring

end IGBlueprint.Lib.N35_2
