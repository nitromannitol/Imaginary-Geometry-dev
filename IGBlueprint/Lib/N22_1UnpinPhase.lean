import IGBlueprint.Laws
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1

/-- Summing the translated unit phase intervals gives Lebesgue intensity,
with endpoints immaterial. -/
theorem volume_sum_unit_translates :
    Measure.sum (fun n : ℤ => (volume.restrict (Icc (0:ℝ) 1)).map (fun t : ℝ=>t+(n:ℝ)))=volume := by
  have hI : volume.restrict (Icc (0:ℝ) 1)=volume.restrict (Ico (0:ℝ) 1) := by
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ t∂(volume : Measure ℝ),t≠1 := by rw [ae_iff];simp
    filter_upwards [hne] with t ht
    apply propext
    simp only [mem_Icc,mem_Ico]
    constructor
    · exact fun h=>⟨h.1,lt_of_le_of_ne h.2 ht⟩
    · exact fun h=>⟨h.1,h.2.le⟩
  rw [hI]
  have hmap (n : ℤ) : (volume.restrict (Ico (0:ℝ) 1)).map (fun t : ℝ=>t+(n:ℝ))=volume.restrict (Ico (n:ℝ) ((n:ℝ)+1)) := by
    have hm : Measurable (fun t : ℝ=>t+(n:ℝ)) := measurable_id.add_const _
    have hv : volume.map (fun t : ℝ=>t+(n:ℝ))=volume := measurePreserving_add_right volume (n:ℝ) |>.map_eq
    ext A hA
    rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),←hv,
      Measure.restrict_apply hA,Measure.map_apply hm (hA.inter measurableSet_Ico)]
    congr 1
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Ico]
    constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2.1],by linarith [h.2.2]⟩
  simp only [hmap]
  rw [←Measure.restrict_iUnion (pairwise_disjoint_Ico_intCast ℝ) (fun _=>measurableSet_Ico),iUnion_Ico_intCast,Measure.restrict_univ]

theorem volume_sum_period_translates {r : ℝ} (hr : 0<r) :
    ENNReal.ofReal r • Measure.sum (fun n : ℤ=> (volume.restrict (Icc (0:ℝ) 1)).map (fun t : ℝ=>r*t+(n:ℝ)*r))=volume := by
  have hm : Measurable (fun t : ℝ=>r*t) := measurable_id.const_mul _
  have h (n : ℤ) : (volume.restrict (Icc (0:ℝ) 1)).map (fun t : ℝ=>r*t+(n:ℝ)*r)=
      ((volume.restrict (Icc (0:ℝ) 1)).map (fun t : ℝ=>t+(n:ℝ))).map (fun t=>r*t) := by
    have ht : Measurable (fun t : ℝ=>t+(n:ℝ)) := measurable_id.add_const _
    rw [Measure.map_map hm ht]
    congr 1
    funext t
    simp only [Function.comp_apply]
    ring
  simp only [h]
  rw [←Measure.map_sum hm.aemeasurable,volume_sum_unit_translates]
  simpa [abs_of_pos hr] using Real.smul_map_volume_mul_left hr.ne'

end IGBlueprint.Lib.N22_1
