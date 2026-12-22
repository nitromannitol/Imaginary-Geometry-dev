import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Node 39.3: two facts on Hilbert spaces

`basis_fam`: an orthonormal family in a closed subspace whose expansions are the projections. `pyth`: the square norm of `x` plus a
combination of finitely many vectors of `Nᗮ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem basis_fam (M : Submodule ℝ H) [CompleteSpace M] : ∃ (ι : Type) (e : ι → H), Orthonormal ℝ e ∧ (∀ i, e i ∈ M) ∧
    ∀ x, HasSum (fun i => ⟪x, e i⟫ • e i) (M.starProjection x) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ M
  refine ⟨w, fun i => (b i : H), b.orthonormal.comp_linearIsometry M.subtypeₗᵢ, fun i => (b i).2, fun x => ?_⟩
  have h1 := (b.hasSum_repr (M.orthogonalProjectionOnto x)).mapL M.subtypeL
  have h2 : (fun i => M.subtypeL (b.repr (M.orthogonalProjectionOnto x) i • b i)) = fun i => ⟪x, (b i : H)⟫ • (b i : H) := by
    funext i
    rw [b.repr_apply_apply, map_smul]
    have h3 : ⟪b i, M.orthogonalProjectionOnto x⟫ = ⟪x, (b i : H)⟫ := by
      rw [real_inner_comm, Submodule.coe_inner]
      change ⟪M.starProjection x, (b i : H)⟫ = _
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (b i).2]
    rw [h3]; rfl
  rw [h2] at h1
  exact h1

theorem pyth (N : Submodule ℝ H) [CompleteSpace N] {n : ℕ} {e : Fin n → H} (he : Orthonormal ℝ e) (heM : ∀ l, e l ∈ Nᗮ) (x : H)
    (t : Fin n → ℝ) : ‖x + ∑ l, t l • e l‖ ^ 2 =
      ‖N.starProjection x‖ ^ 2 + ‖Nᗮ.starProjection x - ∑ l, ⟪x, e l⟫ • e l‖ ^ 2 + ∑ l, (t l + ⟪x, e l⟫) ^ 2 := by
  set a : Fin n → ℝ := fun l => ⟪x, e l⟫ with ha
  set c := Nᗮ.starProjection x with hc
  have h3 : N.starProjection x + c = x := Submodule.starProjection_add_starProjection_orthogonal (K := N) x
  have h4 : x + ∑ l, t l • e l = N.starProjection x + ((c - ∑ l, a l • e l) + ∑ l, (t l + a l) • e l) := by
    conv_lhs => rw [← h3]
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  have hcM : c ∈ Nᗮ := Submodule.starProjection_apply_mem _ _
  have hsM : ∀ u : Fin n → ℝ, ∑ l, u l • e l ∈ Nᗮ := fun u => Nᗮ.sum_mem fun l _ => Nᗮ.smul_mem _ (heM _)
  have o1 : ⟪N.starProjection x, (c - ∑ l, a l • e l) + ∑ l, (t l + a l) • e l⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Nᗮ.add_mem (Nᗮ.sub_mem hcM (hsM a)) (hsM _)) _ (Submodule.starProjection_apply_mem _ _)
  have o2 : ∀ l, ⟪c - ∑ l, a l • e l, e l⟫ = 0 := fun l => by
    have h5 : ⟪c, e l⟫ = a l := by
      rw [hc, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (heM _)]
    rw [inner_sub_left, h5, he.inner_left_fintype, sub_eq_zero]
    simp
  have o3 : ⟪c - ∑ l, a l • e l, ∑ l, (t l + a l) • e l⟫ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [real_inner_smul_right, o2, mul_zero]
  have o4 : ‖∑ l, (t l + a l) • e l‖ ^ 2 = ∑ l, (t l + a l) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  rw [h4, norm_add_sq_real, o1, norm_add_sq_real, o3, o4]
  ring

end IGBlueprint.Lib.N39_3Fin
