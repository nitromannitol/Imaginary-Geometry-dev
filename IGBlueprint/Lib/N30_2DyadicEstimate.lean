import IGBlueprint.Lib.N30_2FiniteRank
import Mathlib.Analysis.SpecificLimits.Basic

/-! The dimension/error estimates from a twice-applied square Poincaré
bound imply the Hilbert--Schmidt estimate by summing dyadic projection
differences. This avoids assuming an infinite-dimensional singular-value
decomposition. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology BigOperators
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2DyadicEstimate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The finite sequence of images of an orthonormal family, in its
square-summable product norm. -/
def familyImage {m : ℕ} (v : Fin m → E) (A : E →L[ℝ] F) : PiLp 2 (fun _ : Fin m => F) :=
  WithLp.toLp 2 (fun i => A (v i))

theorem familyImage_sq {m : ℕ} (v : Fin m → E) (A : E →L[ℝ] F) :
    ‖familyImage v A‖ ^ 2 = ∑ i, ‖A (v i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem familyImage_sub {m : ℕ} (v : Fin m → E) (A B : E →L[ℝ] F) :
    familyImage v (A-B) = familyImage v A - familyImage v B := by
  ext i
  rfl

/-- Projection to a finite-dimensional subspace approximates the
operator with the same bound as its restriction to the orthogonal
complement. -/
theorem norm_sub_proj_le (A : E →L[ℝ] F) (S : Submodule ℝ E) [FiniteDimensional ℝ S]
    {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ x ∈ Sᗮ, ‖A x‖ ≤ ε*‖x‖) (x : E) :
    ‖(A - A.comp S.starProjection) x‖ ≤ ε*‖x‖ := by
  change ‖A x - A (S.starProjection x)‖ ≤ _
  rw [← map_sub,← S.starProjection_orthogonal_val]
  exact (hA _ (show Sᗮ.starProjection x ∈ Sᗮ from (Sᗮ.orthogonalProjectionOnto x).2)).trans (mul_le_mul_of_nonneg_left
    (Sᗮ.norm_starProjection_apply_le x) hε)

/-- The square norm of the image family is bounded by the squared
operator bound times the family's size. -/
theorem norm_familyImage_le {m : ℕ} {v : Fin m → E} (hv : Orthonormal ℝ v)
    (A : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C*‖x‖) :
    ‖familyImage v A‖ ≤ Real.sqrt m * C := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).1
  rw [familyImage_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i, ‖A (v i)‖ ^ 2 ≤ ∑ _ : Fin m, C^2 := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have h := hA (v i)
      rw [hv.norm_eq_one i,mul_one] at h
      exact (sq_le_sq₀ (norm_nonneg _) hC).2 h
    _ = _ := by simp

/-- A dyadic mesh-small operator estimate on subspaces of codimension
O(mesh⁻²) yields a uniform squared Hilbert--Schmidt sum bound. -/
theorem exists_uniform_sum_bound (A : E →L[ℝ] F) (S : ℕ → Submodule ℝ E)
    [∀ n, FiniteDimensional ℝ (S n)] {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdim : ∀ n, (Module.finrank ℝ (S n) : ℝ) ≤ D / ((1/2 : ℝ)^n)^2)
    (hsmall : ∀ n x, x ∈ (S n)ᗮ → ‖A x‖ ≤ C*((1/2 : ℝ)^n)^2*‖x‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ℕ) (v : Fin m → E), Orthonormal ℝ v →
      ∑ i, ‖A (v i)‖ ^ 2 ≤ M := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hrnext (n : ℕ) : r (n+1) = r n/2 := by simp [r,pow_succ,div_eq_mul_inv,mul_comm]
  let B (n : ℕ) := A.comp (S n).starProjection
  have hErr (n : ℕ) (x : E) : ‖(A-B n) x‖ ≤ (C*(r n)^2)*‖x‖ :=
    norm_sub_proj_le A (S n) (mul_nonneg hC (sq_nonneg _)) (hsmall n) x
  have hBzero (n : ℕ) (x : E) (hx : x ∈ (S n)ᗮ) : B n x = 0 := by
    change A ((S n).starProjection x) = 0
    rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx]
    simp
  have hB (n : ℕ) (x : E) : ‖B n x‖ ≤ ‖A‖*‖x‖ :=
    (A.le_opNorm ((S n).starProjection x)).trans
      (mul_le_mul_of_nonneg_left ((S n).norm_starProjection_apply_le x) (norm_nonneg A))
  let K := Real.sqrt (20*D)*C
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hC
  let M := Real.sqrt D * ‖A‖ + 2*K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M^2,sq_nonneg _,fun m v hv => ?_⟩
  have hB0 : ‖familyImage v (B 0)‖ ≤ Real.sqrt D * ‖A‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [familyImage_sq,mul_pow,Real.sq_sqrt hD]
    exact (N30_2FiniteRank.sum_norm_sq_le_of_support hv (B 0) (S 0) (hBzero 0) (norm_nonneg A) (hB 0)).trans
      (mul_le_mul_of_nonneg_right (by simpa using hdim 0) (sq_nonneg _))
  have hDiff (n : ℕ) : ‖familyImage v (B (n+1)-B n)‖ ≤ K*r n := by
    let Q := S (n+1) ⊔ S n
    have hQdim : (Module.finrank ℝ Q : ℝ) ≤ 5*D/(r n)^2 := by
      have hq := Submodule.finrank_add_le_finrank_add_finrank (S (n+1)) (S n)
      have hu : (Module.finrank ℝ Q : ℝ) ≤ (Module.finrank ℝ (S (n+1)) : ℝ) + Module.finrank ℝ (S n) := by
        exact_mod_cast hq
      refine hu.trans ((add_le_add (hdim (n+1)) (hdim n)).trans_eq ?_)
      change D/(r (n+1))^2 + D/(r n)^2 = _
      rw [hrnext]
      field_simp [(hr n).ne']
      ring
    have hzero (x : E) (hx : x ∈ Qᗮ) : (B (n+1)-B n) x = 0 := by
      change B (n+1) x - B n x = 0
      rw [hBzero (n+1) x (Submodule.orthogonal_le le_sup_left hx),
        hBzero n x (Submodule.orthogonal_le le_sup_right hx),sub_zero]
    have hDnorm (x : E) : ‖(B (n+1)-B n) x‖ ≤ (2*C*(r n)^2)*‖x‖ := by
      have he : (B (n+1)-B n) x = (A-B n) x - (A-B (n+1)) x := by
        simp only [ContinuousLinearMap.sub_apply]
        abel
      rw [he]
      refine (norm_sub_le _ _).trans ((add_le_add (hErr n x) (hErr (n+1) x)).trans ?_)
      rw [hrnext]
      nlinarith [mul_nonneg hC (mul_nonneg (sq_nonneg (r n)) (norm_nonneg x))]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (hr n).le)).1
    rw [familyImage_sq]
    refine (N30_2FiniteRank.sum_norm_sq_le_of_support hv (B (n+1)-B n) Q hzero
      (by positivity) hDnorm).trans ((mul_le_mul_of_nonneg_right hQdim (sq_nonneg _)).trans_eq ?_)
    dsimp [K]
    simp only [mul_pow,Real.sq_sqrt (show 0 ≤ 20*D by positivity)]
    field_simp [(hr n).ne']
    ring
  have hBn (n : ℕ) : ‖familyImage v (B n)‖ ≤ Real.sqrt D * ‖A‖ + K*∑ i ∈ Finset.range n, r i := by
    induction n with
    | zero => simpa using hB0
    | succ n ih =>
      have he : familyImage v (B (n+1)) = familyImage v (B (n+1)-B n) + familyImage v (B n) := by
        rw [familyImage_sub,sub_add_cancel]
      rw [he,Finset.sum_range_succ]
      exact (norm_add_le _ _).trans ((add_le_add (hDiff n) ih).trans_eq (by ring))
  have hBound (n : ℕ) : ‖familyImage v (B n)‖ ≤ M := by
    have hsum := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hK
    change K * (∑ i ∈ Finset.range n, r i) ≤ K*2 at hsum
    dsimp [M]
    linarith [hBn n]
  have hAll (n : ℕ) : ‖familyImage v A‖ ≤ M + Real.sqrt m * (C*(r n)^2) := by
    have he : familyImage v A = familyImage v (B n) + familyImage v (A-B n) := by
      rw [familyImage_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hBound n)
      (norm_familyImage_le hv (A-B n) (mul_nonneg hC (sq_nonneg _)) (hErr n)))
  have ht : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht' : Tendsto (fun n => M + Real.sqrt m * (C*(r n)^2)) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul (ht.pow 2)))
  have hfinal : ‖familyImage v A‖ ≤ M := ge_of_tendsto' ht' hAll
  rw [← familyImage_sq]
  exact (sq_le_sq₀ (norm_nonneg _) hM).2 hfinal

end IGBlueprint.Lib.N30_2DyadicEstimate
