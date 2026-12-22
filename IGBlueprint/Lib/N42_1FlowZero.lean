import IGBlueprint.Lib.N42_1FlowAdvance
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N4_3Rep

/-! A zero-duration own threshold consumes the instruction while
leaving the actual physical chart and field unchanged on their
domains. Only the genuine angle labels in the word are updated. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FlowZero
open N42_1FlowAdvance N42_1LiveChart N42_1RayProfile N42_1MarkOrigin
open N42_1HeightInvariant N42_1SampleGeometry N42_1Origin N42_1FreshJoin
open N42_1JoinGeometry N42_1RawRecords StrongMarkov

theorem zero_advance {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan} (hu : u.valid)
    {c : Outward} (hc : Geometry k b u c) {i : BoundaryTurn} (hi : i∈u)
    (hlive : c.state.done=false) (ha : FlowGood k c.state i.θ (c.state.strand k i.θ))
    (hZero : min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life=0) :
    Geometry k b u (c.flow k i) ∧ c.state.past.trace⊆(c.flow k i).state.past.trace := by
  let a := c.state.strand k i.θ
  let d := c.flow k i
  obtain ⟨hchart,hprofile,horigin,hw,hheight⟩ := hc.live hlive
  have hr := ha.1
  have hg := hr.2.1
  have hW := hr.1.1
  have h0 := hr.2.2.1
  have hfin : min (i.test c.log a) a.life≠⊤ := by rw [hZero];exact ENNReal.zero_ne_top
  have hdW : d.state.w=c.state.turn k i.θ := by
    have h := reword_zero hr
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a]
    rw [if_neg hfin,hZero,ENNReal.toNNReal_zero,h]
  have hdC : d.state.chart=c.state.chart∘a.zipChart 0 := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a]
    rw [if_neg hfin,hZero,ENNReal.toNNReal_zero]
  have hdP : d.state.past=c.state.past.join ((a.segment 0).map c.state.chart) := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a]
    rw [if_neg hfin,hZero,ENNReal.toNNReal_zero]
  have hdθ : d.state.last=i.θ := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a]
    rw [if_neg hfin]
  have hdLive : d.state.done=false := by
    change decide (min (i.test c.log a) a.life=⊤)=false
    simp [hfin]
  have hC : EqOn d.state.chart c.state.chart (closure half) := by
    intro z hz
    rw [hdC,Function.comp_apply,zipChart_zero hW h0 hz,id_eq]
  have htr0 : (a.segment 0).trace={pt 0} := by rw [segment_zero hg,trace_c0]
  have htr : (a.segment 0).trace⊆closure half := by
    rw [htr0]
    exact singleton_subset_iff.2 (N1_1.pt_mem_cl (by simp))
  have ha0 : (a.segment 0).start=realPt 0 := by
    rw [segment_zero hg]
    exact N4_3Rep.start_ofFun continuousOn_const
  let p := (a.segment 0).map c.state.chart
  have hstart : p.start=c.state.past.finish := by
    change ((a.segment 0).map c.state.chart).start=c.state.past.finish
    rw [(mapped_ends htr hchart.continuous).1,ha0,hchart.tip]
  have hp0 : ¬p.Nontrivial := by
    change ¬((a.segment 0).map c.state.chart).Nontrivial
    rw [Curve.Nontrivial,N19_2.trace_map_eq htr hchart.continuous,htr0,image_singleton]
    simp
  have hP : d.state.past=c.state.past := hdP.trans (join_trivial_right hstart.symm hp0)
  have hZ (x : ℝ) : d.state.chart (realPt x)=c.state.chart (realPt x) :=
    hC (N1_1.pt_mem_cl (by simp))
  have hNewChart : LiveChart d.state.toCursor := by
    refine ⟨hchart.continuous.congr hC,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      rw [hC hz]
      exact hchart.closed hz
    · intro x hx y hy he
      apply hchart.injective hx hy
      simpa only [hC (subset_closure hx),hC (subset_closure hy)] using he
    · intro z hz
      rw [hC (subset_closure hz),hP]
      exact hchart.free z hz
    · rw [hZ 0,hP,hchart.tip]
    · rw [hC N1_1.pole_mem_closure_half,hchart.infinity]
    · rw [hP]
      exact hchart.finitePast
  have hNewProfile : N42_1RayProfile.Profile d.state.toCursor := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      rw [hC (subset_closure hz)]
      exact hprofile.1 hz
    · change d.state.chart (realPt 0)∈d.state.past.trace
      rw [hZ 0,hP]
      exact hprofile.2.1
    · intro s x hx hfree
      change d.state.chart (realPt x)∉d.state.past.trace at hfree
      rw [hZ x,hP] at hfree
      obtain ⟨y,hy,he,hOrd⟩ := hprofile.2.2.1 s x hx hfree
      exact ⟨y,hy,(hZ x).trans he,by simpa only [hP] using hOrd⟩
    · intro s x y hx hy hlt hfree
      change d.state.chart (realPt x)∉d.state.past.trace at hfree
      rw [hZ x,hP] at hfree
      change d.state.chart (realPt y)∉d.state.past.trace ∧ _
      rw [hZ y,hP,hZ x]
      exact hprofile.2.2.2 s x y hx hy hlt hfree
  have hNewOrigin : MarkOrigin b d.state.toCursor := by
    intro x hx hfree
    change x∈d.state.w.marks at hx
    rw [hdW,turn_marks_eq] at hx
    change d.state.chart (realPt x)∉d.state.past.trace at hfree
    rw [hZ x,hP] at hfree
    obtain ⟨y,hy,he⟩ := horigin x hx hfree
    exact ⟨y,hy,(hZ x).trans he⟩
  have hNewWord : d.state.w.ordered := by rw [hdW];exact N42_1Angle.turn_ordered hw _
  have hReads : Readings k c.state d.state i.θ := by
    intro s x hx hm
    refine Or.inr ⟨x,hx,?_,hZ x,by rw [hdW],?_⟩
    · rwa [hdW,turn_marks_eq] at hm
    · intro h
      rwa [hZ x,hP] at h
  have hSub : c.state.past.trace⊆d.state.past.trace := by rw [hP]
  have hNewHeight := heights_after hk hi hu hheight hw hNewWord hdθ hSub hReads
  refine ⟨⟨?_,?_,?_,?_,?_,fun _=>⟨hNewChart,hNewProfile,hNewOrigin,hNewWord,hNewHeight⟩⟩,hSub⟩
  · rw [hP];exact hc.start
  · rw [hP];exact hc.closed
  · rw [hP];exact hc.simple
  · rw [hP];exact hc.records
  · intro h;rw [hdLive] at h;contradiction

end IGBlueprint.Lib.N42_1FlowZero

#print axioms IGBlueprint.Lib.N42_1FlowZero.zero_advance
