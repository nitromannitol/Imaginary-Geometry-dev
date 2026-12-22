import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

/-! # Itô generators with a rank-one bracket -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint.Lib.Semimart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generator with bracket `v ⊗ v`. -/
theorem itoGen_rank (F : (ι → ℝ) → ℝ) (x β v : ι → ℝ) :
    itoGen F x β (fun i j => v i * v j) =
      fderiv ℝ F x β + (1 / 2) * fderiv ℝ (fderiv ℝ F) x v v := by
  unfold itoGen
  congr 2
  rw [clm_apply_eq_sum (fderiv ℝ (fderiv ℝ F) x v) v]
  have h : ∀ j, fderiv ℝ (fderiv ℝ F) x v (Pi.single j 1) =
      ∑ i, v i * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) := fun j => by
    have := clm_apply_eq_sum
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : ι → ℝ)).comp
        (fderiv ℝ (fderiv ℝ F) x)) v
    exact this
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold D2; ring

/-- The bracket with `v ⊗ v`. -/
theorem brGen_rank (F G : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    brGen F G x (fun i j => v i * v j) = fderiv ℝ F x v * fderiv ℝ G x v := by
  unfold brGen
  rw [clm_apply_eq_sum (fderiv ℝ F x) v, clm_apply_eq_sum (fderiv ℝ G x) v, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold D1; ring

omit [DecidableEq ι] in
/-- Derivatives along a line. -/
theorem fderiv_of_line {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {x v : ι → ℝ} {φ : ℝ → ℝ}
    {φ' : ℝ} (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => F (x + t • v)) (φ t) t)
    (h2 : HasDerivAt φ φ' 0) :
    fderiv ℝ F x v = φ 0 ∧ fderiv ℝ (fderiv ℝ F) x v v = φ' := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (show 2 + 1 ≤ (3 : WithTop ℕ∞) by norm_num)).differentiable (by norm_num)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have e1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F (x + t • v) v) t :=
    fun t => (hd _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have e2 : φ =ᶠ[𝓝 0] fun t => fderiv ℝ F (x + t • v) v := by
    filter_upwards [h1] with t ht using ht.unique (e1 t)
  have e3 : HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • v) v)
      (fderiv ℝ (fderiv ℝ F) (x + (0 : ℝ) • v) v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hd2 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl 0))
  constructor
  · rw [e2.self_of_nhds]; simp only [zero_smul, add_zero]
  · have := (h2.congr_of_eventuallyEq e2.symm).unique e3
    rw [this, zero_smul, add_zero]

theorem itoGen_zero (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    itoGen F x (fun _ => 0) (fun _ _ => 0) = 0 := by
  rw [itoGen_eq]; simp

theorem brGen_zero (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) : brGen F G x (fun _ _ => 0) = 0 := by
  unfold brGen; simp

/-- A cut-off rank-one bracket. -/
theorem itoGen_trunc (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (β v : ℝ → ι → ℝ) (T : ℝ≥0) (u : ℝ) :
    itoGen F x (fun i => trunc T (fun r => β r i) u) (fun i j => trunc T (fun r => v r i * v r j) u) =
      trunc T (fun r => fderiv ℝ F x (β r) + (1 / 2) * fderiv ℝ (fderiv ℝ F) x (v r) (v r)) u := by
  unfold trunc
  by_cases hu : u ≤ T
  · simp only [hu, ite_true]; exact itoGen_rank F x (β u) (v u)
  · simp only [hu, ite_false]; exact itoGen_zero F x

theorem brGen_trunc (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) (v : ℝ → ι → ℝ) (T : ℝ≥0) (u : ℝ) :
    brGen F G x (fun i j => trunc T (fun r => v r i * v r j) u) =
      trunc T (fun r => fderiv ℝ F x (v r) * fderiv ℝ G x (v r)) u := by
  unfold trunc
  by_cases hu : u ≤ T
  · simp only [hu, ite_true]; exact brGen_rank F G x (v u)
  · simp only [hu, ite_false]; exact brGen_zero F G x

omit [DecidableEq ι] in
/-- A rank-one bracket is positive semidefinite. -/
theorem psd_rank (v : ℝ → ι → ℝ) (T : ℝ≥0) (u : ℝ) (y : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, trunc T (fun r => v r i * v r j) u * (y i * y j) := by
  unfold trunc
  by_cases hu : u ≤ T
  · simp only [hu, ite_true]
    have : ∑ i, ∑ j, v u i * v u j * (y i * y j) = (∑ i, v u i * y i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]; exact sq_nonneg _
  · simp [hu]

end IGBlueprint.Lib.N21_3Fin
