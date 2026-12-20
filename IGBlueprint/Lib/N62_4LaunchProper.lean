import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N62_4LaunchExtend
import IGBlueprint.Lib.N4_1Seg

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4

/-- A genuine chord to the pole exits every valid finite launch
strictly before its terminal time. -/
theorem launch_firstTime_lt_one {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {c : Curve} (h0 : c.start=pt 0) (hfin : c.finish=pole) (hc : c.trace⊆closure half) :
    c.firstTime (A.embed '' N.inner.edge.trace)<1 := by
  refine lt_of_le_of_ne (N2_9.firstTime_le_one _ _) ?_
  intro he
  have hsub := N4_1.segment_trace_subset hN hA h0 hc
  change (c.part 0 (c.firstTime (A.embed '' N.inner.edge.trace))).trace⊆_ at hsub
  rw [he,N1_1.part_zero_one] at hsub
  have hp : pole∈c.trace := by exact ⟨1,unitInterval.one_mem,hfin⟩
  have hbad := hsub hp
  obtain ⟨z,hz,heq⟩ := hbad
  exact hA.2.2.2.2.2.1 ⟨z,N4_1.closure_inner_subset hN hz,heq⟩

end IGBlueprint.Lib.N62_4
