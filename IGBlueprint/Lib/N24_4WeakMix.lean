import IGBlueprint.Lib.N24_4WeakLimit

/-! Extend matrix coefficients of isometries from tests to vectors
detected by those tests, in each argument separately. -/
set_option autoImplicit false
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace IGBlueprint.Lib.N24_4

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem weak_coeff {s : Set E} {x : E} (hx : detected s x)
    (U : ℕ → E →ₗᵢ[ℂ] E) (v : ℕ → E) (e : E) (a : ℂ) (C : ℝ)
    (hv : ∀ n, ‖v n‖ = C)
    (ht : ∀ u ∈ s, Tendsto (fun n => ⟪v n,U n u⟫_ℂ) atTop (𝓝 (a * ⟪e,u⟫_ℂ))) :
    Tendsto (fun n => ⟪v n,U n x⟫_ℂ) atTop (𝓝 (a * ⟪e,x⟫_ℂ)) := by
  have hc : 0 ≤ C := (hv 0) ▸ norm_nonneg (v 0)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply tendsto_zero_iff_norm_tendsto_zero.1
  refine weak_limit hx (fun n u => ⟪v n,U n u⟫_ℂ - a * ⟪e,u⟫_ℂ) ?_ ?_
    (C + ‖a‖ * ‖e‖) (by positivity) ?_ ?_
  · intro n u w
    rw [map_add,inner_add_right,inner_add_right]
    ring
  · intro n c u
    rw [map_smul,inner_smul_right,inner_smul_right]
    ring
  · intro n u
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,add_mul,mul_assoc]
    exact add_le_add (by simpa only [hv,LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (v n) (U n u))
      (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _))
  · intro u hu
    simpa only [sub_self] using (ht u hu).sub_const (a * ⟪e,u⟫_ℂ)

theorem weak_mix {s : Set E} {x y : E} (hx : detected s x) (hy : detected s y)
    (U : ℕ → E →ₗᵢ[ℂ] E) (e : E)
    (ht : ∀ u ∈ s, ∀ v ∈ s, Tendsto (fun n => ⟪u,U n v⟫_ℂ) atTop
      (𝓝 (⟪u,e⟫_ℂ * ⟪e,v⟫_ℂ))) :
    Tendsto (fun n => ⟪x,U n y⟫_ℂ) atTop (𝓝 (⟪x,e⟫_ℂ * ⟪e,y⟫_ℂ)) := by
  have h (u) (hu : u ∈ s) := weak_coeff hy U (fun _ => u) e ⟪u,e⟫_ℂ ‖u‖
    (fun _ => rfl) (ht u hu)
  have h' (u) (hu : u ∈ s) : Tendsto (fun n => ⟪U n y,u⟫_ℂ) atTop
      (𝓝 (⟪y,e⟫_ℂ * ⟪e,u⟫_ℂ)) := by
    simpa only [← starRingEnd_apply,map_mul,inner_conj_symm,mul_comm] using (h u hu).star
  have hl := weak_coeff hx (fun _ => LinearIsometry.id) (fun n => U n y) e ⟪y,e⟫_ℂ
    ‖y‖ (fun n => (U n).norm_map y) h'
  simpa only [LinearIsometry.id_apply,← starRingEnd_apply,map_mul,inner_conj_symm,mul_comm] using hl.star

end IGBlueprint.Lib.N24_4
