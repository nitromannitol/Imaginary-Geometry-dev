import IGBlueprint.Lib.N24_5Ray

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- A generated ray cannot spend a nondegenerate interval retracing its past. -/
theorem not_retrace {e : PlaneRay} (he : e.generated) {a b : ℝ} (hab : a < b) :
    ¬ e.η '' Icc a b ⊆ e.trace a := by
  intro hold
  have htrace : e.trace b = e.trace a := by
    apply Subset.antisymm
    · intro z hz
      rcases mem_insert_iff.1 hz with rfl | ⟨s, hs, rfl⟩
      · exact N24_5Ray.zero_mem_trace e a
      · rcases le_or_gt s a with hsa | hsa
        · exact mem_insert_of_mem _ ⟨s, hsa, rfl⟩
        · exact hold ⟨s, ⟨hsa.le, hs⟩, rfl⟩
    · exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hab.le))
  have ha := (N24_5Ray.atTip_of_generated he a).1
  have hb := (N24_5Ray.atTip_of_generated he b).1
  rw [htrace] at hb
  have h := N24_5Ray.exp_le_of_reciprocalDisk (N24_5Ray.zero_mem_trace e a) ha hb
  rw [Real.exp_le_exp] at h
  linarith

end IGBlueprint.Lib.N29_1
