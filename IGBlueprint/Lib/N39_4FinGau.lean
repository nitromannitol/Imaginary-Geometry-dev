import IGBlueprint.Lib.N39_3FinMul

/-!
# Node 39.4: exponential moments of the square norm of a Gaussian vector

`exp_law`: a centred Gaussian vector with covariance norm at most `C₀` and trace `S` has `E exp (t |Y|²) ≤ exp (2 t S)` for `4 t C₀ ≤ 1`. The
dimension does not enter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_3Fin

/-- One coordinate. -/
theorem exp_one {s : ℝ} (hs0 : 0 ≤ s) (hs : 4 * s ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * x ^ 2)) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (Real.exp (2 * s)) := by
  have hb : 0 < 1 / 2 - s := by linarith
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h1 : ∀ x : ℝ, (gaussianPDF 0 1 * fun x : ℝ => ENNReal.ofReal (Real.exp (s * x ^ 2))) x =
      ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2)) := by
    intro x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 3
    ring
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul _) (.of_forall fun x => by positivity), integral_const_mul,
    integral_gaussian]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (√(2 * π))⁻¹ * √(π / (1 / 2 - s)) = √((1 - 2 * s)⁻¹) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    have : 1 - 2 * s ≠ 0 := by linarith
    have : 1 / 2 - s ≠ 0 := by linarith
    field_simp
  rw [h2]
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  rw [← Real.exp_nat_mul, inv_le_comm₀ (by linarith) (Real.exp_pos _), ← Real.exp_neg]
  have h3 := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (2 * s))
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h3
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  push_cast
  nlinarith

variable {m : ℕ}

theorem exp_std {A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {t C₀ : ℝ} (ht : 0 ≤ t)
    (hC : ∀ u, ‖A u‖ ^ 2 ≤ C₀ * ‖u‖ ^ 2) (htC : 4 * (t * C₀) ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (t * ‖A y‖ ^ 2)) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤
      ENNReal.ofReal (Real.exp (2 * t * ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2)) := by
  have hs : (A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).IsSymmetric := hA
  let b := hs.eigenvectorBasis (n := m) (by simp)
  let a := hs.eigenvalues (n := m) (by simp)
  have hab : ∀ i, A (b i) = a i • b i := fun i => hs.apply_eigenvectorBasis _ i
  have hab2 : ∀ i, ‖A (b i)‖ ^ 2 = a i ^ 2 := fun i => by
    rw [hab, norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  have htr : ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 = ∑ i, a i ^ 2 := by
    have h1 : ∀ i : Fin m, ‖A (EuclideanSpace.single i 1)‖ ^ 2 = ∑ j, ‖(⟪b j, A (EuclideanSpace.single i 1)⟫ : ℝ)‖ ^ 2 := fun i =>
      (b.sum_sq_norm_inner_right _).symm
    have h2 : ∀ j : Fin m, a j ^ 2 = ∑ i, ‖(⟪EuclideanSpace.basisFun (Fin m) ℝ i, A (b j)⟫ : ℝ)‖ ^ 2 := fun j => by
      rw [(EuclideanSpace.basisFun (Fin m) ℝ).sum_sq_norm_inner_right, hab2]
    simp only [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.basisFun_apply, ← hA, real_inner_comm]
  have hai : ∀ i, 0 ≤ t * a i ^ 2 ∧ 4 * (t * a i ^ 2) ≤ 1 := fun i => by
    have h1 := hC (b i)
    rw [hab2, b.norm_eq_one, one_pow, mul_one] at h1
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ht) (by norm_num)).trans htC⟩
  rw [htr, stdGaussian_eq_map_pi_orthonormalBasis b, lintegral_map (by fun_prop) (by fun_prop)]
  have h3 : ∀ x : Fin m → ℝ, ENNReal.ofReal (Real.exp (t * ‖A (∑ i, x i • b i)‖ ^ 2)) = ∏ i, ENNReal.ofReal (Real.exp (t * a i ^ 2 * x i ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
    congr 2
    have h4 : A (∑ i, x i • b i) = ∑ i, (x i * a i) • b i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hab, smul_smul]
    rw [h4, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conj_trivial]
    ring
  simp only [h3]
  have hm : ∀ i, Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (t * a i ^ 2 * x ^ 2)) := fun i => by fun_prop
  have h5 : ∫⁻ x : Fin m → ℝ, ∏ i, ENNReal.ofReal (Real.exp (t * a i ^ 2 * x i ^ 2)) ∂Measure.pi (fun _ => gaussianReal 0 1) =
      ∏ i, ∫⁻ x, ENNReal.ofReal (Real.exp (t * a i ^ 2 * x ^ 2)) ∂gaussianReal 0 1 := by
    refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : Fin m → ℝ) => ENNReal.ofReal (Real.exp (t * a i ^ 2 * x i ^ 2)))
      (iIndepFun_pi (X := fun i x => ENNReal.ofReal (Real.exp (t * a i ^ 2 * x ^ 2))) fun i => (hm i).aemeasurable)
      fun i => (hm i).comp (measurable_pi_apply i)).trans (Finset.prod_congr rfl fun i _ => ?_)
    have h6 := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).lintegral_comp (hm i)
    exact h6
  rw [h5]
  refine (Finset.prod_le_prod fun i _ => exp_one (hai i).1 (hai i).2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The exponential moment of the square norm.** -/
theorem exp_law {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H)
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν]
    (h : ∀ u : EuclideanSpace ℝ (Fin m), ∫ y, cis ⟪u, y⟫ ∂ν = charGaussian 0 (‖L u‖ ^ 2)) {t C₀ : ℝ} (ht : 0 ≤ t)
    (hC : ∀ u, ‖L u‖ ^ 2 ≤ C₀ * ‖u‖ ^ 2) (htC : 4 * (t * C₀) ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (t * ‖y‖ ^ 2)) ∂ν ≤ ENNReal.ofReal (Real.exp (2 * t * ∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2)) := by
  obtain ⟨A, hA, hA2, hA3⟩ := fac L
  rw [hA3 ν 0 inferInstance fun u => by rw [inner_zero_right]; exact h u, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [zero_add, ← hA2]
  exact exp_std hA ht (fun u => (hA2 u).le.trans (hC u)) htC

end IGBlueprint.Lib.N39_4Fin
