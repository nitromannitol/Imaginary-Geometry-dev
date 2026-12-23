import IGBlueprint.Lib.N39_3FinGau

/-!
# Node 39.3: Gaussian laws in finite dimension

`fac`: a law with the characteristic function of mean `v` and form `‖L u‖²` is the image of the standard Gaussian law under
`y ↦ v + A y` with `A` self-adjoint, `‖A u‖ = ‖L u‖`. `mul_exp`: its exponential moments. `mul_ball`: a lower bound for a ball.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace MatrixOrder

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint

variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The matrix of the form `‖L u‖²`. -/
def grm (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫

theorem lin_exp (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) (u : EuclideanSpace ℝ (Fin m)) :
    L u = ∑ i, u i • L (EuclideanSpace.single i 1) := by
  have h : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => L.map_smul _ _

theorem grm_form (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) (u : EuclideanSpace ℝ (Fin m)) :
    dotProduct (u : Fin m → ℝ) ((grm L).mulVec u) = ‖L u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lin_exp L u, sum_inner]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, grm, Matrix.of_apply, mul_comm]

theorem grm_psd (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) : (grm L).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [grm, Matrix.conjTranspose_apply, real_inner_comm]
  · have := grm_form L (WithLp.toLp 2 x)
    simp only [star_trivial]
    exact this ▸ sq_nonneg _

theorem root {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    (∀ x y, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (CFC.sqrt S) x, y⟫ =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (CFC.sqrt S) y⟫) ∧
    ∀ u : EuclideanSpace ℝ (Fin m), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (CFC.sqrt S) u‖ ^ 2 = dotProduct (u : Fin m → ℝ) (S.mulVec u) := by
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (CFC.sqrt S)) := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have h1 : ∀ x y, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (CFC.sqrt S) x, y⟫ =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) (CFC.sqrt S) y⟫ := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa) x y
  refine ⟨h1, fun u => ?_⟩
  rw [← real_inner_self_eq_norm_sq, h1, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.inner_toEuclideanCLM]

theorem fac (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) : ∃ A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
    (∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) ∧ (∀ u, ‖A u‖ ^ 2 = ‖L u‖ ^ 2) ∧ ∀ (ν : Measure (EuclideanSpace ℝ (Fin m))) (v : EuclideanSpace ℝ (Fin m)),
      IsProbabilityMeasure ν → (∀ u : EuclideanSpace ℝ (Fin m), ∫ y, cis ⟪u, y⟫ ∂ν = charGaussian ⟪u, v⟫ (‖L u‖ ^ 2)) →
      ν = (stdGaussian (EuclideanSpace ℝ (Fin m))).map fun y => v + A y := by
  have hS := grm_psd L
  refine ⟨_, (root hS).1, fun u => ((root hS).2 u).trans (grm_form L u), fun ν v hν h => ?_⟩
  change ν = multivariateGaussian v (grm L)
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_multivariateGaussian hS, charFun_apply]
  have h2 := h u
  unfold cis charGaussian at h2
  simp only [real_inner_comm u] at h2 ⊢
  rw [h2, grm_form]
  congr 1
  push_cast
  ring

/-- The form of a difference. -/
theorem dif {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H)
    (L' : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H') (h : ∀ u, ‖L' u‖ ^ 2 ≤ ‖L u‖ ^ 2) :
    ∃ C : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m), ∀ u, ‖C u‖ ^ 2 = ‖L u‖ ^ 2 - ‖L' u‖ ^ 2 := by
  have h1 : ∀ u : EuclideanSpace ℝ (Fin m), dotProduct (u : Fin m → ℝ) ((grm L - grm L').mulVec u) = ‖L u‖ ^ 2 - ‖L' u‖ ^ 2 := fun u => by
    rw [Matrix.sub_mulVec, dotProduct_sub, grm_form, grm_form]
  have hS : (grm L - grm L').PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((grm_psd L).1.sub (grm_psd L').1) fun x => ?_
    have := h1 (WithLp.toLp 2 x)
    simp only [star_trivial]
    exact this ▸ sub_nonneg.2 (h _)
  exact ⟨_, fun u => ((root hS).2 u).trans (h1 u)⟩

theorem std_mass (v : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2)) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = 1 := by
  have h := congrArg (fun μ => μ univ) (std_shift v)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

theorem mul_exp {A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (v u : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp ⟪u, y⟫) ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).map fun y => v + A y) =
      ENNReal.ofReal (Real.exp (⟪u, v⟫ + ‖A u‖ ^ 2 / 2)) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have h : ∀ y, ENNReal.ofReal (Real.exp ⟪u, v + A y⟫) =
      ENNReal.ofReal (Real.exp (⟪u, v⟫ + ‖A u‖ ^ 2 / 2)) * ENNReal.ofReal (Real.exp (⟪A u, y⟫ - ‖A u‖ ^ 2 / 2)) := fun y => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_add_right, hA]
    congr 2
    ring
  simp only [h]
  rw [lintegral_const_mul _ (by fun_prop), std_mass, mul_one]

theorem mul_ball {A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (h1 : ∀ u, ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2) (h2 : ∀ u, 3 / 4 * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2) (v x₀ : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    ENNReal.ofReal (Real.exp (-(4 / 3 * (‖x₀‖ ^ 2 + ‖v‖ ^ 2)))) * gb m r ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).map fun y => v + A y) (closedBall x₀ r) := by
  have hinj : Function.Injective (A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h3 := h2 u
    have h4 : A u = 0 := hu
    rw [h4, norm_zero] at h3
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by nlinarith [sq_nonneg ‖u‖]))
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj (x₀ - v)
  have hw' : A w = x₀ - v := hw
  have h5 : 3 / 4 * ‖w‖ ^ 2 ≤ 2 * (‖x₀‖ ^ 2 + ‖v‖ ^ 2) := by
    refine (h2 w).trans ?_
    rw [hw']
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x₀ v) 2, sq_nonneg (‖x₀‖ - ‖v‖)]
  rw [Measure.map_apply (by fun_prop) measurableSet_closedBall]
  refine le_trans ?_ ((ball_lower w r).trans (measure_mono fun y hy => ?_))
  · gcongr
    linarith
  · have h6 : v + A y - x₀ = A (y - w) := by rw [map_sub, hw']; abel
    rw [mem_preimage, mem_closedBall, dist_eq_norm, h6]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (h1 _)).trans ?_
    rwa [mem_closedBall, dist_eq_norm] at hy

end IGBlueprint.Lib.N39_3Fin
