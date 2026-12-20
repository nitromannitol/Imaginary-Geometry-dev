import IGBlueprint.Lib.N28_3BoundaryRescale
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2

open N28_3

theorem verticalScale_mul {r s : ℝ} (hr : r≠0) (hs : s≠0) (z : ℂ) :
    verticalScale r hr (verticalScale s hs z)=verticalScale (r*s) (mul_ne_zero hr hs) z := by
  apply Complex.ext <;> simp [mul_assoc]

theorem verticalScale_one (z : ℂ) : verticalScale 1 one_ne_zero z=z := by
  apply Complex.ext <;> simp

/-- Exact directional derivatives of the rescaled holomorphic chart.
Every vertical direction introduces a factor of the strip height. -/
theorem rescaled_chart_derivative {F : ℂ→ℂ} {r : ℝ} (hr : r≠0) (z : ℂ) (n : ℕ)
    (hF : ContDiffAt ℂ n F (verticalScale r hr z)) (m : Fin n→ℂ) :
    iteratedFDeriv ℝ n (fun w => verticalScale r⁻¹ (inv_ne_zero hr) (F (verticalScale r hr w))) z m =
      verticalScale r⁻¹ (inv_ne_zero hr) ((∏ j, verticalScale r hr (m j))*iteratedDeriv n F (verticalScale r hr z)) := by
  let E := verticalScale r hr
  let E' := verticalScale r⁻¹ (inv_ne_zero hr)
  change iteratedFDeriv ℝ n (E' ∘ (F ∘ E)) z m = _
  rw [E'.iteratedFDeriv_comp_left]
  have he := E.iteratedFDerivWithin_comp_right F (s:=univ) uniqueDiffOn_univ (x:=z) (mem_univ _) n
  simp only [preimage_univ,iteratedFDerivWithin_univ] at he
  rw [he]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h := hF.restrictScalars_iteratedFDeriv (𝕜:=ℝ)
  rw [←h]
  change E' ((iteratedFDeriv ℂ n F (E z)) (fun j => E (m j))) = _
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,smul_eq_mul]

theorem verticalScale_norm_le {r : ℝ} (hr : 0<r) (hr1 : r≤1) (z : ℂ) :
    ‖verticalScale r hr.ne' z‖≤‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [←normSq_eq_norm_sq,←normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp only [verticalScale_re,verticalScale_im]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hr1 hr1 hr.le zero_le_one) (sq_nonneg z.im)
  nlinarith

theorem verticalScale_inv_norm_le {r : ℝ} (hr : 0<r) (hr1 : r≤1) (z : ℂ) :
    ‖verticalScale r⁻¹ (inv_ne_zero hr.ne') z‖≤r⁻¹*‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow,←normSq_eq_norm_sq,←normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp only [verticalScale_re,verticalScale_im]
  have hi : (1:ℝ)≤r⁻¹ := (one_le_inv₀ hr).2 hr1
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hi hi zero_le_one (by positivity)) (sq_nonneg z.re)
  nlinarith

end IGBlueprint.Lib.N59_2
