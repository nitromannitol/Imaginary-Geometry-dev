import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite-dimensional energy projections satisfy the Bessel estimate
needed for the Hilbert--Schmidt argument at the original boundary in
Section 30.2. The Hilbert space is real, as is the Dirichlet energy. -/

set_option autoImplicit false
noncomputable section

open Set BigOperators
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2FiniteRank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The sum of squared projection norms over an orthonormal family is
at most the dimension of the finite-dimensional target space. -/
theorem sum_projection_sq_le_finrank {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal ℝ v) (S : Submodule ℝ E) [FiniteDimensional ℝ S] :
    ∑ i, ‖S.orthogonalProjectionOnto (v i)‖ ^ 2 ≤ (Module.finrank ℝ S : ℝ) := by
  let b := stdOrthonormalBasis ℝ S
  calc
    ∑ i, ‖S.orthogonalProjectionOnto (v i)‖ ^ 2 =
        ∑ i, ∑ j, ‖⟪b j,S.orthogonalProjectionOnto (v i)⟫‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (b.sum_sq_norm_inner_right _).symm
    _ = ∑ j, ∑ i, ‖⟪b j,S.orthogonalProjectionOnto (v i)⟫‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, ‖(b j : E)‖ ^ 2 := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      calc
        _ = ∑ i, ‖⟪v i,(b j : E)⟫‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [S.inner_orthogonalProjectionOnto_eq_of_mem_left,real_inner_comm]
        _ ≤ ‖(b j : E)‖ ^ 2 := hv.sum_inner_products_le (b j : E)
    _ = (Module.finrank ℝ S : ℝ) := by
      calc
        _ = ∑ _ : Fin (Module.finrank ℝ S), (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          change ‖b j‖ ^ 2 = 1
          rw [b.norm_eq_one,one_pow]
        _ = _ := by simp

/-- If a bounded operator is supported on a finite-dimensional domain
subspace, its squared Hilbert--Schmidt sums are controlled by dimension
times squared operator bound. -/
theorem sum_norm_sq_le_of_support {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal ℝ v) (A : E →L[ℝ] F) (S : Submodule ℝ E) [FiniteDimensional ℝ S]
    (hzero : ∀ x ∈ Sᗮ, A x = 0) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C*‖x‖) :
    ∑ i, ‖A (v i)‖ ^ 2 ≤ (Module.finrank ℝ S : ℝ)*C^2 := by
  have he (x : E) : A x = A (S.starProjection x) := by
    have hz := hzero _ (S.sub_starProjection_mem_orthogonal x)
    rw [map_sub,sub_eq_zero] at hz
    exact hz
  calc
    ∑ i, ‖A (v i)‖ ^ 2 ≤ ∑ i, C^2 * ‖S.orthogonalProjectionOnto (v i)‖ ^ 2 := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [he,mul_comm (C^2),← mul_pow,mul_comm]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hA (S.starProjection (v i)))
    _ = C^2 * ∑ i, ‖S.orthogonalProjectionOnto (v i)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ C^2 * (Module.finrank ℝ S : ℝ) := mul_le_mul_of_nonneg_left
      (sum_projection_sq_le_finrank hv S) (sq_nonneg C)
    _ = _ := mul_comm _ _

end IGBlueprint.Lib.N30_2FiniteRank
