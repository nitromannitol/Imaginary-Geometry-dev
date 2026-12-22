import IGBlueprint.Lib.N42_1StepGeometry
import IGBlueprint.Lib.N42_1StepProgress

/-! Rank progress of the literal outward construction. An unused
finite threshold leaves the word unready at the same angle. An unused
finite connector reaches its actual first untouched original vertex. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RankAdvance
open N42_1StepGeometry N42_1FlowAdvance N42_1SampleGeometry
open N42_1StepProgress N42_1Progress N42_1Result N42_1RayRecords
open N42_1RawRecords N42_1FreshJoin N42_1LiveChart N42_1RecordOperations

private theorem live_of_not_ended {c : Outward} {u : BoundaryPlan} (h : ¬c.ended u) :
    c.state.done=false := by
  cases he : c.state.done with
  | false => rfl
  | true => exact (h (Or.inl he)).elim

/-- An unused connector whose resulting state is still live is the
full finite connector to its nearest remaining mark. -/
theorem unused_walk_rank {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} (hc : Geometry k b u c) (hlive : c.state.done=false)
    {i : BoundaryTurn} (hi : i∈u) (hn : ¬c.state.runs k i.θ)
    (he : ¬(c.goAlong k i).ended u) (hidx : (c.goAlong k i).index=c.index) :
    rank b u (c.goAlong k i)<rank b u c := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  let τ := i.walk c.log s
  let d := c.goAlong k i
  have hnrun : ¬w.ready := fun h=>hn ⟨hlive,h⟩
  have hUnused : ¬τ≤L := by
    intro h
    have hIdx : d.index=c.index+1 := by simp [d,Outward.goAlong,Outward.push,w,s,L,τ,h]
    have hidx' : d.index=c.index := hidx
    omega
  have hmin : min τ L=L := min_eq_right (le_of_lt (lt_of_not_ge hUnused))
  have hfin : min τ L≠⊤ := by
    intro h
    apply he
    left
    change decide (min τ L=⊤)=true
    simp [h]
  have hL : L≠⊤ := by rwa [hmin] at hfin
  let q := linePiece 0 (s.sign*L.toReal)
  have hdP : d.state.past=c.state.past.join (q.map c.state.chart) := by
    dsimp [d,Outward.goAlong,Outward.push,w,s,L,τ,q]
    rw [if_neg hfin,hmin]
  obtain ⟨hchart,hprofile,horigin,hw,hheight⟩ := hc.live hlive
  have hq : q.trace=realPt '' uIcc 0 (s.sign*L.toReal) := line_trace _
  have hqClosed : q.trace⊆closure half := by
    rw [hq]
    rintro _ ⟨x,hx,rfl⟩
    exact N1_1.pt_mem_cl (by simp)
  have h0 : q.start=realPt 0 := by
    rw [show q=linePiece 0 _ from rfl,←linePiece_eq,N4_3Rep.start_ofRaw]
    simp [rawLine]
    change realPt (((0:unitInterval):ℝ)*(s.sign*L.toReal))=realPt 0
    rw [Set.Icc.coe_zero,zero_mul]
  have hjoin : c.state.past.finish=(q.map c.state.chart).start := by
    rw [(mapped_ends hqClosed hchart.continuous).1,h0,hchart.tip]
  have htrace : d.state.past.trace=c.state.past.trace∪(c.state.chart∘realPt) '' uIcc 0 (s.sign*L.toReal) := by
    rw [hdP,N42_1JoinGeometry.trace_join hjoin,N19_2.trace_map_eq hqClosed hchart.continuous,hq,Set.image_image]
    rfl
  exact connector_decreases hk hi hheight hprofile horigin hw hnrun hL (le_of_eq hidx.symm) htrace

/-- An unused active instruction has reached its own finite positive
natural threshold and immediately becomes unready at that angle. -/
theorem unused_flow_unready {k : ℝ} {c : Outward} {u : BoundaryPlan}
    {i : BoundaryTurn} (ha : FlowGood k c.state i.θ (c.state.strand k i.θ))
    (he : ¬(c.flow k i).ended u) (hidx : (c.flow k i).index=c.index) :
    ¬(c.flow k i).state.runs k i.θ := by
  let a := c.state.strand k i.θ
  let τ := i.test c.log a
  let d := c.flow k i
  have hUnused : ¬τ≤a.life := by
    intro h
    have hIdx : d.index=c.index+1 := by simp [d,Outward.flow,Outward.push,a,τ,h]
    have hidx' : d.index=c.index := hidx
    omega
  have hmin : min τ a.life=a.life := min_eq_right (le_of_lt (lt_of_not_ge hUnused))
  have hfin : min τ a.life≠⊤ := by
    intro h
    apply he
    left
    change decide (min τ a.life=⊤)=true
    simp [h]
  let T := (min τ a.life).toNNReal
  have hTl : (T:ℝ≥0∞)=a.life := (ENNReal.coe_toNNReal hfin).trans hmin
  have hT : 0<T := by
    have hpos : (0:ℝ≥0∞)<(T:ℝ≥0∞) := hTl.symm ▸ ha.2.1
    exact ENNReal.coe_lt_coe.1 hpos
  have hdW : d.state.w=a.reword (c.state.turn k i.θ) T := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a,τ,T]
    rw [if_neg hfin]
  have hdLast : d.state.last=i.θ := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a,τ,T]
    rw [if_neg hfin]
  obtain ⟨_,hβ⟩ := ha.2.2.1
  have h := N42_1NaturalEnd.not_runs_after_natural_end ha.1.1 hβ hT hTl hdW
  rwa [hdLast] at h

/-- Two consecutive actual geometrically valid steps have literal
termination or strict rank decrease, with no extra stopping premise. -/
theorem two_steps {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} (he : ¬c.ended u) (hc : Geometry k b u c)
    (hnextGeom : Geometry k b u (c.step k u))
    (hLaunch : ∀ i,u[c.index]?=some i→c.state.runs k i.θ→FlowGood k c.state i.θ (c.state.strand k i.θ))
    (htrace : c.state.past.trace⊆(c.step k u).state.past.trace)
    (htrace' : (c.step k u).state.past.trace⊆((c.step k u).step k u).state.past.trace) :
    (c.step k u).ended u ∨ rank b u (c.step k u)<rank b u c ∨
      ((c.step k u).step k u).ended u ∨ rank b u ((c.step k u).step k u)<rank b u c := by
  apply progress_of_branches he htrace
  · intro i hi hr hd hidx
    exact unused_walk_rank hk hc (live_of_not_ended he) (List.mem_of_getElem? hi) hr hd hidx
  · intro i hi hr hd hidx
    exact unused_flow_unready (hLaunch i hi hr) hd hidx
  · intro i hi hr hd hidx
    dsimp only
    have hstep : c.step k u=c.flow k i := by simp [Outward.step,he,hi,hr]
    rw [hstep] at hnextGeom htrace'
    refine ⟨htrace',?_⟩
    intro j hj hjr hde hjidx
    exact unused_walk_rank hk hnextGeom (live_of_not_ended hd) (List.mem_of_getElem? hj) hjr hde hjidx

end IGBlueprint.Lib.N42_1RankAdvance

#print axioms IGBlueprint.Lib.N42_1RankAdvance.unused_walk_rank
#print axioms IGBlueprint.Lib.N42_1RankAdvance.unused_flow_unready
#print axioms IGBlueprint.Lib.N42_1RankAdvance.two_steps
