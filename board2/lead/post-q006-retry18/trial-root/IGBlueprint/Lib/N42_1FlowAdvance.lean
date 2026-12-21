import IGBlueprint.Lib.N42_1SegmentGeometry
import IGBlueprint.Lib.N42_1FreshJoin
import IGBlueprint.Lib.N42_1FlowReadings
import IGBlueprint.Lib.N42_1MarkOrigin
import IGBlueprint.Lib.N42_1ZipAccess
import IGBlueprint.Lib.N42_1Origin

/-! Propagate the actual live physical geometry across a positive
finite flow cut, using the exact closed chart and same sampled strand.
The complete and zero-duration cases are handled separately. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FlowAdvance

open N42_1LiveChart N42_1RayProfile N42_1MarkOrigin N42_1HeightInvariant
open N42_1SampleGeometry N42_1SegmentGeometry N42_1FreshJoin
open N42_1ClosedChart N42_1ZipAccess InteractingSLE

/-- Geometric facts preserved at each genuine finite step. The actual
sampling law supplies the next vertex exclusion at a live stage. -/
structure Geometry (k : ℝ) (b : Steps) (u : BoundaryPlan) (c : Outward) : Prop where
  start : c.state.past.start=realPt 0
  closed : c.state.past.trace⊆closure half
  simple : c.state.past.Nontrivial→c.state.past.Simple
  records : Outward.recordsOnly c.state.past
  completed : c.state.done=true→c.state.past.finish=pole
  live : c.state.done=false→LiveChart c.state.toCursor ∧
    N42_1RayProfile.Profile c.state.toCursor ∧ MarkOrigin b c.state.toCursor ∧
    c.state.w.ordered ∧ c.heights k b u

/-- One finite positive-duration actual flow updates the physical
trace, its marked bank, and its exact boundary height readings. -/
theorem positive_advance {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan} (hu : u.valid)
    {c : Outward} (hc : Geometry k b u c) {i : BoundaryTurn} (hi : i∈u)
    (hlive : c.state.done=false) (ha : FlowGood k c.state i.θ (c.state.strand k i.θ))
    (hfin : min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life≠⊤)
    (hpos : 0<(min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life).toNNReal) :
    Geometry k b u (c.flow k i) ∧ c.state.past.trace⊆(c.flow k i).state.past.trace := by
  let a := c.state.strand k i.θ
  let τ := i.test c.log a
  let T := (min τ a.life).toNNReal
  let d := c.flow k i
  have ht : (T:ℝ≥0∞)=min τ a.life := ENNReal.coe_toNNReal hfin
  have hTl : (T:ℝ≥0∞)≤a.life := ht.trans_le (min_le_right _ _)
  obtain ⟨hchart,hprofile,horigin,hw,hheight⟩ := hc.live hlive
  have haData := ha
  obtain ⟨hr,hLife,⟨β,hβ⟩,hs,hI,hread,hmarks,hfreshReal⟩ := haData
  have hW := hr.1.1
  have h0 := hr.2.2.1
  have hg := hr.2.1
  have hword : (c.state.turn k i.θ).ordered := N42_1Angle.turn_ordered hw _
  have hdW : d.state.w=a.reword (c.state.turn k i.θ) T := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a,τ,T]
    rw [if_neg hfin]
  have hdC : d.state.chart=c.state.chart∘a.zipChart T := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a,τ,T]
    rw [if_neg hfin]
  have hdP : d.state.past=c.state.past.join ((a.segment T).map c.state.chart) := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a,τ,T]
    rw [if_neg hfin]
  have hdθ : d.state.last=i.θ := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a,τ,T]
    rw [if_neg hfin]
  have hdLive : d.state.done=false := by
    change decide (min τ a.life=⊤)=false
    simp [hfin]
  obtain ⟨ha0,haEnd,htr,hpole,haSimple,haRecords⟩ := finite_piece ha hpos hTl
  have hFresh := finite_fresh ha hchart hTl
  obtain ⟨hStart,hEnd,hTrace,hClosed,hSimple,hRecords⟩ :=
    fresh_join hchart hprofile hc.start hc.closed hc.simple hc.records htr ha0
      (fun _=>haSimple) haRecords hFresh
  rw [←hdP] at hStart hEnd hTrace hClosed hSimple hRecords
  have hTrack : d.state.past.trace=c.state.past.trace∪(c.state.chart∘pt) '' a.track T := by
    rw [hTrace,N4_6PrefixGeom.trace_segment_generated hg,Set.image_image]
  have hSubset : c.state.past.trace⊆d.state.past.trace := by rw [hTrace];exact subset_union_left
  obtain ⟨hZc,hZclosed,hZH,hZ0,hZpole,hZeq⟩ := zipChart_closed hg hW h0 hpos hTl
  obtain ⟨hZmaps,hZinj,hZfree⟩ := zip_access hg hW h0 hpos hTl
  have hZtip : a.zipChart T (pt 0)=(a.segment T).finish := hZ0.trans haEnd.symm
  have hLiveNew : LiveChart d.state.toCursor :=
    compose_live hchart hprofile hZc hZclosed hZmaps hZinj hZfree hZtip hZpole htr hpole hFresh hdC hTrace hEnd
  have hProfileNew : N42_1RayProfile.Profile d.state.toCursor := flow_profile hprofile hg hW h0 hpos hTl hdC hTrack
  have hOriginNew : MarkOrigin b d.state.toCursor := flow_origin horigin hg hr.1 hβ hpos hTl hdW hdC hTrack
  have hWordNew : d.state.w.ordered := by
    rw [hdW]
    exact (N4_1.terminal_force_order hr.1 hβ hpos hTl).1
  have hNew (z : ℂ) (hz : z∈a.track T) : c.state.chart (pt z)∈d.state.past.trace := by
    rw [hTrack]
    exact Or.inr ⟨z,hz,rfl⟩
  have hPrior (y : ℝ) (hy : (y:ℂ)∉a.track T) (hyNew : c.state.chart (realPt y)∈d.state.past.trace) :
      c.state.chart (realPt y)∈c.state.past.trace := by
    by_contra hFree
    have hy0 : y≠0 := fun he=>hFree (he.symm ▸ hprofile.2.1)
    obtain ⟨s,hs⟩ := exists_side_ray hy0
    rw [hTrack] at hyNew
    obtain ⟨v,hv,he⟩ := hyNew.resolve_left hFree
    obtain ⟨r,hrTime,rfl⟩ := hv
    have hvr : (a.η r)∈QuantumZipper.Hbar := hg.2.1 _ ((ENNReal.coe_le_coe.2 hrTime.2).trans hTl)
    have hvy := free_fiber hprofile hs hFree hvr he
    exact hy ⟨r,hrTime,hvy⟩
  have hReadings := N42_1FlowReadings.flow_readings hk hw hg hr.1 hβ hpos hTl hdW hdC hNew hPrior
  have hHeightNew := heights_after hk hi hu hheight hw hWordNew hdθ hSubset hReadings
  refine ⟨⟨hStart,hClosed,hSimple,hRecords,fun h=>False.elim (by rw [hdLive] at h;contradiction),
    fun _=>⟨hLiveNew,hProfileNew,hOriginNew,hWordNew,hHeightNew⟩⟩,hSubset⟩

end IGBlueprint.Lib.N42_1FlowAdvance

#print axioms IGBlueprint.Lib.N42_1FlowAdvance.Geometry
#print axioms IGBlueprint.Lib.N42_1FlowAdvance.positive_advance
