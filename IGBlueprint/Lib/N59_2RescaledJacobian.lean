import IGBlueprint.Lib.N59_2VerticalChart
import IGBlueprint.Lib.N28_3MobiusBank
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

/-- The smooth rescaled Möbius formula has the physical inverse
Jacobian as its real derivative determinant at every positive scale. -/
theorem rescaled_mobius_det {a b c d t : ℝ} (hdet : 0<a*d-b*c)
    (ht : 0<t) {z : ℂ} (hz : z∈H) :
    (fderiv ℝ (fun w => rescaledMobius a b c d (t,w)) z).det=
      Complex.normSq (((a:ℂ)*d-b*c)/((c:ℂ)*restoreHeight (t,z)+d)^2) := by
  let G := QuantumZipper.CA.realMobius a b c d
  let E := verticalScale t ht.ne'
  let E' := verticalScale t⁻¹ (inv_ne_zero ht.ne')
  have hE (w : ℂ) : E w=restoreHeight (t,w) := by
    apply Complex.ext <;> simp [E]
  have hMap : (fun w => rescaledMobius a b c d (t,w))=(fun w => E' (G (E w))) := by
    funext w
    apply restoreHeight_injective t ht.ne'
    change restoreHeight (t,rescaledMobius a b c d (t,w))=restoreHeight (t,E' (G (E w)))
    rw [restore_rescaledMobius,←hE w]
    have he : restoreHeight (t,E' (G (E w)))=G (E w) := by
      apply Complex.ext <;> simp [E',←mul_assoc,ht.ne']
    exact he.symm
  have hH : E z∈H := by
    change 0<(E z).im
    rw [hE,restoreHeight_im]
    exact mul_pos ht hz
  rw [hMap]
  have hd := hasDerivAt_realMobius (a:=a) (b:=b) (QuantumZipper.CA.realMobius_denom_ne_zero hdet hH)
  rw [rescaled_chart_det ht.ne' z hd.differentiableAt,hd.deriv,hE]

end IGBlueprint.Lib.N59_2
