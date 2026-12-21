import IGBlueprint.Lib.N59_2RescaledChartDet
import IGBlueprint.Lib.N28_3MobiusBank
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
namespace IGBlueprint.Lib.N59_2
open N28_3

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
