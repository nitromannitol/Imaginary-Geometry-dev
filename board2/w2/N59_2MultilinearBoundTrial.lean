import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
open Complex
namespace IGBlueprint.Lib.N59_2

/-- In two real dimensions the norm of a multilinear map is bounded
by the sum of its values on the real and imaginary unit directions. -/
theorem multilinear_norm_basis_sum {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℂ) :
    ‖M‖ ≤ ∑ e : Fin n→Fin 2, ‖M (fun j => if e j=0 then 1 else I)‖ := by
  let b (j : Fin 2) : ℂ := if j=0 then 1 else I
  change ‖M‖≤∑ e : Fin n→Fin 2, ‖M (fun j => b (e j))‖
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro m
  let c (i : Fin n) (j : Fin 2) : ℝ := if j=0 then (m i).re else (m i).im
  have hm : m=fun i => ∑ j : Fin 2,c i j • b j := by
    funext i
    rw [Fin.sum_univ_two]
    simpa [c,b,Complex.real_smul] using (Complex.re_add_im (m i)).symm
  calc
    ‖M m‖ = ‖∑ e : Fin n→Fin 2,(∏ j,c j (e j)) • M (fun j => b (e j))‖ := by
      rw [hm,M.map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      rw [M.map_smul_univ]
    _ ≤ ∑ e : Fin n→Fin 2, ‖(∏ j,c j (e j)) • M (fun j => b (e j))‖ := norm_sum_le _ _
    _ ≤ ∑ e : Fin n→Fin 2, (∏ j,‖m j‖)*‖M (fun j => b (e j))‖ := by
      apply Finset.sum_le_sum
      intro e he
      rw [norm_smul,norm_prod]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      rw [Real.norm_eq_abs]
      by_cases h : e j=0
      · simpa [c,h] using abs_re_le_norm (m j)
      · simpa [c,h] using abs_im_le_norm (m j)
    _ = _ := by rw [mul_comm,Finset.mul_sum]

end IGBlueprint.Lib.N59_2
