import IGBlueprint.Lib.N42_1WalkAdvance
import IGBlueprint.Lib.N42_1FlowZero

/-! Infinite flow or connector completes the actual directed curve at
the pole. Finite cuts (including zero) preserve the same live geometry. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Completion
open N42_1FlowAdvance N42_1SampleGeometry N42_1SegmentGeometry
open N42_1InfiniteGeometry N42_1FreshJoin N42_1RayRecords

theorem flow_complete {k : ℝ} {b : Steps} {u : BoundaryPlan}
    {c : Outward} (hc : Geometry k b u c) {i : BoundaryTurn}
    (hlive : c.state.done=false) (ha : FlowGood k c.state i.θ (c.state.strand k i.θ))
    (hfull : min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life=⊤) :
    Geometry k b u (c.flow k i) ∧ c.state.past.trace⊆(c.flow k i).state.past.trace := by
  let a := c.state.strand k i.θ
  let d := c.flow k i
  have hL : a.life=⊤ := top_unique (hfull.symm ▸ min_le_right _ _)
  obtain ⟨hchart,hprofile,horigin,hw,hheight⟩ := hc.live hlive
  have hData := ha
  obtain ⟨hr,hpos,hβ,hs,hI,hread,hmarks,hfresh⟩ := hData
  obtain ⟨ha0,haEnd,htr,hsimple,hrecords⟩ := infinite_geometry hr.2.1 hs hL
  have hFresh := infinite_fresh ha hchart hL
  obtain ⟨hStart,hEnd,hTrace,hClosed,hSimple,hRecords⟩ :=
    fresh_join hchart hprofile hc.start hc.closed hc.simple hc.records htr ha0
      (fun _=>hsimple) hrecords hFresh
  have hdP : d.state.past=c.state.past.join (a.path.map c.state.chart) := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a]
    rw [if_pos hfull]
    rfl
  have hdDone : d.state.done=true := by
    change decide (min (i.test c.log a) a.life=⊤)=true
    exact decide_eq_true hfull
  rw [←hdP] at hStart hEnd hTrace hClosed hSimple hRecords
  rw [haEnd,hchart.infinity] at hEnd
  exact ⟨⟨hStart,hClosed,hSimple,hRecords,fun _=>hEnd,fun h=>False.elim (by rw [hdDone] at h;contradiction)⟩,
    by rw [hTrace];exact subset_union_left⟩

theorem walk_complete {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} (hc : Geometry k b u c) {i : BoundaryTurn} (hi : i∈u)
    (hlive : c.state.done=false) (hn : ¬(c.state.turn k i.θ).ready)
    (hfull : min (i.walk c.log (Outward.forward (c.state.turn k i.θ) i.atTie))
      (Outward.lengthToVertex (c.state.turn k i.θ) (Outward.forward (c.state.turn k i.θ) i.atTie))=⊤) :
    Geometry k b u (c.goAlong k i) ∧ c.state.past.trace⊆(c.goAlong k i).state.past.trace := by
  let s := Outward.forward (c.state.turn k i.θ) i.atTie
  let d := c.goAlong k i
  obtain ⟨hchart,hprofile,horigin,hw,hheight⟩ := hc.live hlive
  have hFresh := N42_1RayProfile.selected_ray_fresh hk hi hheight hprofile hw hn
  obtain ⟨hStart,hEnd,hClosed,hSimple,hRecords⟩ :=
    complete_ray_geometry hchart hprofile hc.start hc.closed hc.simple hc.records s hFresh
  have hdP : d.state.past=(c.state.toCursor.complete (alongRay s)).past := by
    dsimp [d,Outward.goAlong,Outward.push,s]
    rw [if_pos hfull]
  have hdDone : d.state.done=true := by
    change decide (min (i.walk c.log s) (Outward.lengthToVertex (c.state.turn k i.θ) s)=⊤)=true
    exact decide_eq_true hfull
  rw [←hdP] at hStart hEnd hClosed hSimple hRecords
  have htr : (alongRay s).trace⊆closure half := by
    intro z hz
    rcases ray_trace_cases s hz with h|h|⟨x,hx,h⟩
    · rw [h];exact N1_1.pt_mem_cl (by simp)
    · rw [h];exact N1_1.pole_mem_closure_half
    · rw [h];exact N1_1.pt_mem_cl (by simp)
  have hJoin : c.state.past.finish=((alongRay s).map c.state.chart).start := by
    rw [(mapped_ends htr hchart.continuous).1,N5_2.ray_along_start]
    exact hchart.tip.symm
  have hSub : c.state.past.trace⊆d.state.past.trace := by
    rw [hdP]
    change c.state.past.trace⊆(c.state.past.join ((alongRay s).map c.state.chart)).trace
    rw [N42_1JoinGeometry.trace_join hJoin]
    exact subset_union_left
  exact ⟨⟨hStart,hClosed,hSimple,hRecords,fun _=>hEnd,fun h=>False.elim (by rw [hdDone] at h;contradiction)⟩,hSub⟩

theorem flow_step {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan} (hu : u.valid)
    {c : Outward} (hc : Geometry k b u c) {i : BoundaryTurn} (hi : i∈u)
    (hlive : c.state.done=false) (ha : FlowGood k c.state i.θ (c.state.strand k i.θ)) :
    Geometry k b u (c.flow k i) ∧ c.state.past.trace⊆(c.flow k i).state.past.trace := by
  let t := min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life
  by_cases ht : t=⊤
  · exact flow_complete hc hlive ha ht
  by_cases h0 : t=0
  · exact N42_1FlowZero.zero_advance hk hu hc hi hlive ha h0
  · exact positive_advance hk hu hc hi hlive ha ht (ENNReal.toNNReal_pos h0 ht)

theorem walk_step {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {u : BoundaryPlan} (hu : u.valid) {c : Outward} (hc : Geometry k b u c)
    {i : BoundaryTurn} (hi : i∈u) (hlive : c.state.done=false) (hn : ¬(c.state.turn k i.θ).ready) :
    Geometry k b u (c.goAlong k i) ∧ c.state.past.trace⊆(c.goAlong k i).state.past.trace := by
  by_cases ht : min (i.walk c.log (Outward.forward (c.state.turn k i.θ) i.atTie))
      (Outward.lengthToVertex (c.state.turn k i.θ) (Outward.forward (c.state.turn k i.θ) i.atTie))=⊤
  · exact walk_complete hk hc hi hlive hn ht
  · exact N42_1WalkAdvance.finite_advance hk hb hu hc hi hlive hn ht

end IGBlueprint.Lib.N42_1Completion

#print axioms IGBlueprint.Lib.N42_1Completion.flow_complete
#print axioms IGBlueprint.Lib.N42_1Completion.walk_complete
#print axioms IGBlueprint.Lib.N42_1Completion.flow_step
#print axioms IGBlueprint.Lib.N42_1Completion.walk_step
