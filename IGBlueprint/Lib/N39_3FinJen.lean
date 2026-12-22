import IGBlueprint.Lib.N39_3FinMul

/-!
# Node 39.3: the average of the exponential moments

`jen`: the average over a standard Gaussian `y` of `exp (⟪v, y⟫ - ‖C y‖² / 2)` is large if `v` is large and `C` has small trace norm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

variable {m : ℕ}

theorem mean (i : Fin m) : Integrable (fun y : EuclideanSpace ℝ (Fin m) => y i) (stdGaussian (EuclideanSpace ℝ (Fin m))) ∧
    ∫ y, y i ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = 0 := by
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id, ?_⟩
  exact integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem mom (i j : Fin m) : Integrable (fun y : EuclideanSpace ℝ (Fin m) => y i * y j) (stdGaussian (EuclideanSpace ℝ (Fin m))) ∧
    ∫ y, y i * y j ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = if i = j then 1 else 0 := by
  have h2 : ∀ k : Fin m, MemLp (fun y : EuclideanSpace ℝ (Fin m) => y k) 2 (stdGaussian (EuclideanSpace ℝ (Fin m))) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' IsGaussian.memLp_two_id
  refine ⟨(h2 i).integrable_mul (h2 j), ?_⟩
  have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin m))) (S := 1) Matrix.PosSemidef.one i j
  rw [multivariateGaussian_zero_one, covariance_eq_sub (h2 i) (h2 j), (mean i).2, zero_mul, sub_zero, Matrix.one_apply] at h
  exact h

variable (C : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))

theorem sq_exp (y v : EuclideanSpace ℝ (Fin m)) : ‖C (y + v)‖ ^ 2 =
    (∑ i, ∑ j, y i * y j * ⟪C (EuclideanSpace.single i 1), C (EuclideanSpace.single j 1)⟫) +
      (∑ i, y i * (2 * ⟪C (EuclideanSpace.single i 1), C v⟫)) + ‖C v‖ ^ 2 := by
  have h := lin_exp (C : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) y
  have h' : C y = ∑ i, y i • C (EuclideanSpace.single i 1) := h
  rw [map_add, norm_add_sq_real]
  congr 2
  · rw [← real_inner_self_eq_norm_sq, h', sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  · rw [h', sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    ring

theorem sq_mean (v : EuclideanSpace ℝ (Fin m)) : Integrable (fun y => ‖C (y + v)‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))) ∧
    ∫ y, ‖C (y + v)‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = ∑ i, ‖C (EuclideanSpace.single i 1)‖ ^ 2 + ‖C v‖ ^ 2 := by
  simp only [sq_exp]
  have i1 : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin m) => ∑ j, y i * y j * ⟪C (EuclideanSpace.single i 1), C (EuclideanSpace.single j 1)⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := fun i => integrable_finsetSum _ fun j _ => (mom i j).1.mul_const _
  have i2 : Integrable (fun y : EuclideanSpace ℝ (Fin m) => ∑ i, y i * (2 * ⟪C (EuclideanSpace.single i 1), C v⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := integrable_finsetSum _ fun i _ => (mean i).1.mul_const _
  have i3 := integrable_finsetSum Finset.univ fun i _ => i1 i
  refine ⟨(i3.add i2).add (integrable_const _), ?_⟩
  refine ((integral_add (i3.add i2) (integrable_const _)).trans (congrArg (· + _) (integral_add i3 i2))).trans ?_
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => (mean i).1.mul_const _]
  simp only [integral_mul_const, (mean _).2, zero_mul, Finset.sum_const_zero, add_zero, integral_const, probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (mom i j).1.mul_const _]
  simp only [integral_mul_const, (mom _ _).2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact real_inner_self_eq_norm_sq _

theorem sq_tr (v : EuclideanSpace ℝ (Fin m)) : ‖C v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ i, ‖C (EuclideanSpace.single i 1)‖ ^ 2 := by
  have h : C v = ∑ i, v i • C (EuclideanSpace.single i 1) := lin_exp (C : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) v
  have h1 : ‖C v‖ ≤ ∑ i, |v i| * ‖C (EuclideanSpace.single i 1)‖ := by
    rw [h]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_))
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sq_abs]

/-- **The average.** -/
theorem jen (hC : ∑ i, ‖C (EuclideanSpace.single i 1)‖ ^ 2 ≤ 1 / 8) (v : EuclideanSpace ℝ (Fin m)) :
    ENNReal.ofReal (Real.exp (7 / 16 * ‖v‖ ^ 2 - 1 / 16)) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖C y‖ ^ 2 / 2)) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  have h1 : ∀ y, ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖C y‖ ^ 2 / 2)) = ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / 2)) *
      (ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2)) * ENNReal.ofReal (Real.exp (-(‖C y‖ ^ 2 / 2)))) := fun y => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2)) * ENNReal.ofReal (Real.exp (-(‖C y‖ ^ 2 / 2)))
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(‖C (y + v)‖ ^ 2 / 2))) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    rw [← lintegral_map (f := fun y => ENNReal.ofReal (Real.exp (-(‖C y‖ ^ 2 / 2)))) (g := fun y => y + v) (by fun_prop) (by fun_prop),
      std_shift, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    rfl
  simp only [h1]
  rw [lintegral_const_mul _ (by fun_prop), h2]
  set c := (1 / 8 + ‖v‖ ^ 2 / 8) / 2 with hc
  have h3 := sq_mean C v
  have h4 : ∫ y, ‖C (y + v)‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ 2 * c := by
    rw [h3.2, hc]
    nlinarith [sq_tr C v, mul_le_mul_of_nonneg_left hC (sq_nonneg ‖v‖)]
  have i1 : Integrable (fun y => Real.exp (-c) * (1 + c - ‖C (y + v)‖ ^ 2 / 2)) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    ((integrable_const _).sub (h3.1.div_const 2)).const_mul _
  have h5 : ENNReal.ofReal (Real.exp (-c)) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(‖C (y + v)‖ ^ 2 / 2))) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    have i2 : Integrable (fun y => Real.exp (-(‖C (y + v)‖ ^ 2 / 2))) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith [sq_nonneg ‖C (y + v)‖])
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (.of_forall fun y => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (integral_mono i1 i2 fun y => ?_))
    · rw [integral_const_mul, integral_sub (integrable_const _) (h3.1.div_const 2), integral_div, integral_const, probReal_univ, one_smul]
      nlinarith [Real.exp_pos (-c)]
    · have e1 : Real.exp (-(‖C (y + v)‖ ^ 2 / 2)) = Real.exp (-c) * Real.exp (c - ‖C (y + v)‖ ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      beta_reduce
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (c - ‖C (y + v)‖ ^ 2 / 2)]
  refine le_trans ?_ (mul_le_mul_right h5 _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_))
  rw [hc]
  ring

end IGBlueprint.Lib.N39_3Fin
