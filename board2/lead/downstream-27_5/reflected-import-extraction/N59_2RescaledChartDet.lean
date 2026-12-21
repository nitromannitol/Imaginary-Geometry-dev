import IGBlueprint.Lib.N59_2VerticalChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- Conjugation by the height-rescaling coordinate leaves the actual
two-dimensional Jacobian determinant of a holomorphic chart unchanged. -/
theorem rescaled_chart_det {F : ℂ→ℂ} {r : ℝ} (hr : r≠0) (z : ℂ)
    (hF : DifferentiableAt ℂ F (verticalScale r hr z)) :
    (fderiv ℝ (fun w => verticalScale r⁻¹ (inv_ne_zero hr) (F (verticalScale r hr w))) z).det =
      Complex.normSq (deriv F (verticalScale r hr z)) := by
  let E := verticalScale r hr
  let E' := verticalScale r⁻¹ (inv_ne_zero hr)
  have hder := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp := E'.toContinuousLinearMap.hasFDerivAt.comp z (hder.comp z E.toContinuousLinearMap.hasFDerivAt)
  change HasFDerivAt (fun w => E' (F (E w))) (E'.toContinuousLinearMap.comp
    (((1:ℂ→L[ℂ]ℂ).smulRight (deriv F (E z))).restrictScalars ℝ |>.comp E.toContinuousLinearMap)) z at hcomp
  rw [hcomp.fderiv]
  have hInv : E'=E.symm := by
    ext w
    apply E.injective
    rw [E.apply_symm_apply]
    change verticalScale r hr (verticalScale r⁻¹ (inv_ne_zero hr) w)=w
    apply Complex.ext <;> simp [←mul_assoc,hr]
  rw [hInv]
  change LinearMap.det ((E.symm.toLinearEquiv : ℂ→ₗ[ℝ]ℂ) ∘ₗ
    (((1:ℂ→L[ℂ]ℂ).smulRight (deriv F (E z))).restrictScalars ℝ).toLinearMap ∘ₗ
      (E.toLinearEquiv : ℂ→ₗ[ℝ]ℂ))=_
  have he := LinearMap.det_conj
    (((1:ℂ→L[ℂ]ℂ).smulRight (deriv F (E z))).restrictScalars ℝ).toLinearMap E.symm.toLinearEquiv
  change LinearMap.det ((E.symm.toLinearEquiv : ℂ→ₗ[ℝ]ℂ) ∘ₗ
    (((1:ℂ→L[ℂ]ℂ).smulRight (deriv F (E z))).restrictScalars ℝ).toLinearMap ∘ₗ
      (E.toLinearEquiv : ℂ→ₗ[ℝ]ℂ))= _ at he
  rw [he]
  rw [←Algebra.norm_complex_apply,Algebra.norm_apply]
  congr 1
  apply LinearMap.ext
  intro v
  change v*deriv F (E z)=deriv F (E z)*v
  exact mul_comm _ _

end IGBlueprint.Lib.N59_2
