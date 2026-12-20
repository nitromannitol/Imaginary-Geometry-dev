import IGBlueprint.Lib.N62_4MergeEvent
import IGBlueprint.Lib.N62_4TailEquality
import IGBlueprint.Lib.N15_1Same

set_option autoImplicit false
noncomputable section
open Set
open IGBlueprint.Lib.N15_1
namespace IGBlueprint.Lib.N62_4

/-- A common proper terminal suffix of simple curves reaching the pole
supplies a rational-clock merger test, at any requested clock below one. -/
theorem mergesAfter_of_tail {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (hcf : c.finish=pole) (hdf : d.finish=pole) {s t : ℝ} (hs : s∈Ioo 0 1) (ht : t∈Ioo 0 1)
    (he : c.part s 1=d.part t 1) {T : ℝ} (hT : T<1) : mergesAfter T c d := by
  obtain ⟨q,hq,hq1⟩ := exists_rat_btwn (max_lt hs.2 hT)
  have hsq := (le_max_left s T).trans_lt hq
  have hTq := (le_max_right s T).trans_lt hq
  have hq0 := hs.1.trans hsq
  have hsub : (c.part (q:ℝ) 1).trace⊆(d.part t 1).trace := by
    rw [←he,N15_1.trace_part c hq0.le hq1.le le_rfl,N15_1.trace_part c hs.1.le hs.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left hsq.le)
  have hqmem : c.run q∈(d.part t 1).trace := hsub (by
    rw [N15_1.trace_part c hq0.le hq1.le le_rfl]
    exact ⟨q,⟨le_rfl,hq1.le⟩,rfl⟩)
  rw [N15_1.trace_part d ht.1.le ht.2.le le_rfl] at hqmem
  obtain ⟨r,hr,hrun⟩ := hqmem
  have hr0 := ht.1.trans_le hr.1
  have hr1 : r<1 := by
    refine lt_of_le_of_ne hr.2 ?_
    intro h
    have heq : c.run q=c.run 1 := by rw [←hrun,h]; exact hdf.trans hcf.symm
    exact hq1.ne (hc ⟨hq0.le,hq1.le⟩ unitInterval.one_mem heq)
  have hno : c.run q≠d.start := by
    intro h
    exact hr0.ne' (hd ⟨hr0.le,hr1.le⟩ unitInterval.zero_mem (hrun.trans h))
  have htail : d.part r 1=c.part q 1 := by
    apply terminal_subarc_of_trace hd (N4_5B.simple_part hc hq0.le hq1 le_rfl)
    · exact hsub.trans (by rw [N15_1.trace_part d ht.1.le ht.2.le le_rfl]; exact image_mono (Icc_subset_Icc_left ht.1.le))
    · rw [N1_1J.part_finish]; exact hcf.trans hdf.symm
    · exact ⟨hr0.le,hr1⟩
    · rw [N1_1J.part_start]; exact hrun
  refine ⟨q,hTq,⟨hq0,hq1⟩,hdf,hno,?_⟩
  unfold Curve.between
  rw [←hrun,firstTime_run hd ⟨hr0.le,hr1.le⟩,←hdf,show d.finish=d.run 1 from rfl,
    firstTime_run hd unitInterval.one_mem]
  exact htail.symm

end IGBlueprint.Lib.N62_4
