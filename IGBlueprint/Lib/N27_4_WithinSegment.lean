import IGBlueprint.Lib.N27_4_ThroughEarlier
import IGBlueprint.Lib.N4_1SegmentMap

/-! A launch reads its segment from the segment of a later one (Node 27.4, card 164). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem within_segment {N M : Nest} (hN : N.valid) (hM : M.valid)
    {X Y : Launch} (hX : X.valid N) (hY : Y.valid M)
    (hd : Disjoint (X.embed '' closure (onSphere N.inner.inside)) (Y.embed '' M.inner.edge.trace))
    {c d : Curve} (hc : c.start = pt 0) (hc' : c.trace ⊆ closure half)
    (hd₀ : d.start = pt 0) (hd' : d.trace ⊆ closure half)
    (he : Y.segment M c = Y.segment M d) : X.segment N c = X.segment N d := by
  have hcl := N4_1.isClosed_E hN hX
  have h1 := congrArg (N4_1.launchRecordMap M Y) he
  rw [N4_1.launchRecordMap_segment hM hY hc hc',
    N4_1.launchRecordMap_segment hM hY hd₀ hd'] at h1
  have g1 : Disjoint (c.through (X.embed '' N.inner.edge.trace)).trace
      (Y.embed '' M.inner.edge.trace) :=
    hd.mono_left (N4_1.segment_trace_subset hN hX hc hc')
  have g2 : Disjoint (d.through (X.embed '' N.inner.edge.trace)).trace
      (Y.embed '' M.inner.edge.trace) :=
    hd.mono_left (N4_1.segment_trace_subset hN hX hd₀ hd')
  have h2 := congrArg (fun q : Curve => q.through (X.embed '' N.inner.edge.trace)) h1
  have h3 : c.through (X.embed '' N.inner.edge.trace) =
      d.through (X.embed '' N.inner.edge.trace) :=
    (through_earlier hcl g1).symm.trans (h2.trans (through_earlier hcl g2))
  unfold Launch.segment
  rw [h3]

end IGBlueprint.Lib.N27_4
