import IGBlueprint.Lib.N24_5Ray

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Equal past traces at two distinct capacities contradict the reciprocal disk normalization. -/
theorem not_retrace_of_atTip {e : PlaneRay} {a b : ℝ} (hab : a < b)
    (hA : e.atTip a) (hB : e.atTip b) :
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
  have ha := hA.1
  have hb := hB.1
  rw [htrace] at hb
  have h := N24_5Ray.exp_le_of_reciprocalDisk (N24_5Ray.zero_mem_trace e a) ha hb
  rw [Real.exp_le_exp] at h
  linarith

/-- A generated ray cannot spend a nondegenerate interval retracing its past. -/
theorem not_retrace {e : PlaneRay} (he : e.generated) {a b : ℝ} (hab : a < b) :
    ¬ e.η '' Icc a b ⊆ e.trace a :=
  not_retrace_of_atTip hab (N24_5Ray.atTip_of_generated he a) (N24_5Ray.atTip_of_generated he b)

end IGBlueprint.Lib.N29_1
