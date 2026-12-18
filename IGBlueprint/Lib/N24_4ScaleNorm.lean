import IGBlueprint.Lib.N24_4AnnulusDual
import InteractingSLE.Spec.Supplement.FlowDilate

/-! Cancellation of the outer radius against the rescaled test norm in two dimensions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P InteractingSLE.FlowDilate

theorem scale_size (b : ℝ) {r : ℝ} (hr : 0 < r) (w : ℂ → ℝ) :
    (b*r) * Real.sqrt (∫ z, (r⁻¹ ^ 2 * w (aff r⁻¹ 0 z)) ^ 2) =
      b * Real.sqrt (∫ z, w z ^ 2) := by
  simp_rw [mul_pow]
  rw [integral_const_mul,integral_comp_aff (m := 0) (inv_pos.mpr hr) (fun z => w z ^ 2),
    smul_eq_mul,← mul_assoc,show (r⁻¹ ^ 2) ^ 2 * (r⁻¹ ^ 2)⁻¹ = r⁻¹ ^ 2 by
      field_simp,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  field_simp

theorem scale_support {a b r : ℝ} (hr : 0 < r) {w : ℂ → ℝ}
    (hs : Function.support w ⊆ ann 0 a b) :
    Function.support (fun z => r⁻¹ ^ 2 * w (aff r⁻¹ 0 z)) ⊆ ann 0 (a*r) (b*r) := by
  intro z hz
  have h : w (aff r⁻¹ 0 z) ≠ 0 := fun h => hz (mul_eq_zero_of_right _ h)
  have he := hs h
  simp only [ann,Set.mem_ofPred_eq,aff,sub_zero,Complex.ofReal_zero,add_zero,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le,← div_eq_inv_mul] at he ⊢
  exact ⟨(le_div_iff₀ hr).mp he.1,(div_le_iff₀ hr).mp he.2⟩

end IGBlueprint.Lib.N24_4
