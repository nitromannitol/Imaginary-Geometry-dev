import IGBlueprint.Lib.N24_4Plane
import IGBlueprint.Lib.N21_2Unique

/-! The regular whole-plane field is stationary under any nonzero
complex dilation and addition of a deterministic constant. Nonzero
resonant masses drop out by the defining character identity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace IGBlueprint.Lib.N24_4
open N24_5 N21_2

theorem scale_character {a : ℂ} (ha : a ≠ 0) (c : ℝ) {r : ℝ} (hr : 0 < r)
    {φ : PlaneTest} (hφ : resonant r φ) (h : WPField r) :
    (h.inChart ⊤ (fun z => a*z) (fun _ => c)).character φ =
      h.character (push ha φ) * cis (c * mass φ) := by
  unfold ModField.inChart
  rw [character_reduce hr hφ,pullAdd_scale_apply ha,N21_2.cis_add]
  rfl

theorem isWPField_scale {a : ℂ} (ha : a ≠ 0) (c : ℝ) {r : ℝ} (hr : 0 < r)
    {μ : Measure (WPField r)} (hμ : IsWPField μ) :
    IsWPField (μ.map fun h => h.inChart ⊤ (fun z => a*z) (fun _ => c)) := by
  have := hμ.1
  have hm := measurable_inChart_scale hr ha c
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ.1,?_⟩
  intro φ hφ
  have hp : resonant r (push ha φ) := by simpa only [resonant,mass_push] using hφ
  rw [integral_map hm.aemeasurable (measurable_character hr hφ).aestronglyMeasurable]
  simp_rw [scale_character ha c hr hφ]
  rw [integral_mul_const,hμ.2 _ hp,mass_push]
  split
  · rename_i h
    rw [planeCov_scale ha φ h,h]
    simp [cis]
  · exact zero_mul _

theorem scale_preserving {a : ℂ} (ha : a ≠ 0) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun h : WPField r => h.inChart ⊤ (fun z => a*z) (fun _ => c))
      (wpField r) (wpField r) := by
  have hν : IsWPField (wpField r) := Classical.epsilon_spec (exists_isWPField hr)
  exact ⟨measurable_inChart_scale hr ha c,isWPField_unique hr (isWPField_scale ha c hr hν) hν⟩

end IGBlueprint.Lib.N24_4
