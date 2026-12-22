import IGBlueprint.Lib.N42_1ShapeStep
import IGBlueprint.Lib.N42_1InitialInvariant

/-! The coded and literal state stay synchronized at each actual
geometrically safe launch, including the whole continuous retained
history and the original-field affine live replay. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StateInvariant
open N42_1OutwardCode N42_1RecordAgreement N42_1ReplayInvariant
open N42_1ExecuteExact N42_1InitialInvariant N42_1FlowAdvance N42_1StepGeometry
open N42_1ShapeStep N42_1SampleGeometry N42_1Iteration N42_1LiveChart N42_1EventRead

structure GoodState (k : ℝ) (b : Steps) (u : BoundaryPlan) (p : State) (c : Outward) : Prop where
  matched : StateMatches p c
  geometry : Geometry k b u c
  chart : ContinuousOn c.state.chart (closure half)
  log : ∀ e∈c.log,continuousEvent e
  shape : c.state.done=false→ReplayShape k b p.1 c

theorem initial_good {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (u : BoundaryPlan) (g : HField) :
    GoodState k b u (initial k b g) (Outward.initial k b g) := by
  refine ⟨initial_state_matches k b g,initial_geometry hk hb u g,?_,?_,fun _=>initial_shape k b g⟩
  · rw [N42_1InitialGeometry.initial_chart];exact continuous_id.continuousOn
  · simp [Outward.initial]

/-- Every retained flow event has all coordinates continuous, also at
an inclusive finite natural threshold. -/
theorem flow_history {k : ℝ} {c : Outward} {i : BoundaryTurn}
    (hC : ContinuousOn c.state.chart (closure half)) (hLog : ∀ e∈c.log,continuousEvent e)
    (hRead : FlowReads c k i) :
    ContinuousOn (c.flow k i).state.chart (closure half) ∧
      ∀ e∈(c.flow k i).log,continuousEvent e := by
  let a := c.state.strand k i.θ
  let τ := i.test c.log a
  let t := min τ a.life
  obtain ⟨hW,hV,hη,h0,hg,hInf,hFin⟩ := hRead
  have hChart : ContinuousOn (c.flow k i).state.chart (closure half) := by
    by_cases he : t=⊤
    · dsimp [Outward.flow,Outward.push,SwitchState.advance,a,τ,t]
      rw [if_pos he]
      exact hC
    · dsimp [Outward.flow,Outward.push,SwitchState.advance,a,τ,t]
      rw [if_neg he]
      exact hC.comp (hFin he).2.2.1 (hFin he).2.2.2.1
  refine ⟨hChart,?_⟩
  let e₀ : WordEvent := ⟨i.θ,some (if t=⊤ then a else RootData.stopped a t.toNNReal),none,t,
    decide (a.life≤τ),decide (τ≤a.life)⟩
  intro e he
  change e∈c.log++[e₀] at he
  rcases List.mem_append.1 he with h|h
  · exact hLog e h
  have hEq : e=e₀ := List.mem_singleton.1 h
  subst e
  intro x hx
  have hx' : x=(if t=⊤ then a else RootData.stopped a t.toNNReal) :=
    (by simpa [e₀] using hx : (if t=⊤ then a else RootData.stopped a t.toNNReal)=x).symm
  subst x
  split_ifs
  · exact ⟨hW,hV,hη⟩
  · exact N42_1StoppedRecord.continuous_stopped hW hV hη _

/-- The literal real connector preserves continuity of the old chart
and adds only an inactive event to the retained history. -/
theorem walk_history {k : ℝ} {c : Outward} {i : BoundaryTurn}
    (hC : ContinuousOn c.state.chart (closure half)) (hLog : ∀ e∈c.log,continuousEvent e) :
    ContinuousOn (c.goAlong k i).state.chart (closure half) ∧
      ∀ e∈(c.goAlong k i).log,continuousEvent e := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  let τ := i.walk c.log s
  let t := min τ L
  let y := s.sign*t.toReal
  refine ⟨?_,?_⟩
  · by_cases he : t=⊤
    · dsimp [Outward.goAlong,Outward.push,w,s,L,τ,t]
      rw [if_pos he]
      exact hC
    · dsimp [Outward.goAlong,Outward.push,w,s,L,τ,t]
      rw [if_neg he]
      exact hC.comp (N5_2.continuous_translate _).continuousOn (N5_2L.translate_closure (a:=(y:ℂ)) (by simp))
  · intro e he
    change e∈c.log++[⟨i.θ,none,some s,t,decide (L≤τ),decide (τ≤L)⟩] at he
    rcases List.mem_append.1 he with h|h
    · exact hLog e h
    · rw [List.mem_singleton.1 h]
      simp [continuousEvent]

/-- All deterministic parts of the state advance, using only the
genuine current sampled-flow property supplied by the conditional law. -/
theorem good_step {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {u : BoundaryPlan} (hu : u.valid) {p : State} {c : Outward} (hc : GoodState k b u p c)
    (hLaunch : ∀ i,u[c.index]?=some i→c.state.runs k i.θ→FlowGood k c.state i.θ (c.state.strand k i.θ)) :
    GoodState k b u (step k u p) (c.step k u) ∧ c.avoidsVertices k u ∧
      c.state.past.trace⊆(c.step k u).state.past.trace := by
  obtain ⟨ha,hGeo,hSub⟩ := step_geometry hk hb hu hc.geometry hLaunch
  have hMatch := step_matches hc.matched hc.log hc.chart (u:=u) (fun i hi he=>by
    have hLive : c.state.done=false := by
      cases h : c.state.done with
      | false=>rfl
      | true=>exact (he (Or.inl h)).elim
    obtain ⟨hChart,hProfile,_,hWord,_⟩ := hc.geometry.live hLive
    exact ⟨N42_1Angle.turn_ordered hWord _,fun h=>flowReads hChart (hLaunch i hi h),fun _=>walkReads hChart⟩)
  have hRest : ContinuousOn (c.step k u).state.chart (closure half) ∧
      (∀ e∈(c.step k u).log,continuousEvent e) ∧
      ((c.step k u).state.done=false→ReplayShape k b (step k u p).1 (c.step k u)) := by
    by_cases he : c.ended u
    · rw [Outward.step,if_pos he,step,if_pos ((ended_iff hc.matched.1).2 he)]
      exact ⟨hc.chart,hc.log,hc.shape⟩
    · have hLive : c.state.done=false := by
        cases h : c.state.done with
        | false=>rfl
        | true=>exact (he (Or.inl h)).elim
      obtain ⟨hChart,hProfile,_,hWord,_⟩ := hc.geometry.live hLive
      have hidx : c.index<u.length := lt_of_not_ge fun h=>he (Or.inr h)
      let i := u[c.index]
      have hi : u[c.index]?=some i := List.getElem?_eq_getElem hidx
      have ho : (c.state.turn k i.θ).ordered := N42_1Angle.turn_ordered hWord _
      rw [Outward.step,if_neg he,hi,step,if_neg (fun h=>he ((ended_iff hc.matched.1).1 h)),hc.matched.1.2.1]
      unfold atIndex
      rw [hi]
      dsimp only
      by_cases hr : c.state.runs k i.θ
      · rw [if_pos hr]
        have hRead := flowReads hChart (hLaunch i hi hr)
        obtain ⟨hC,hL⟩ := flow_history hc.chart hc.log hRead
        exact ⟨hC,hL,flow_shape hc.matched hc.log hChart hProfile ho hr (hc.shape hLive) hRead⟩
      · rw [if_neg hr]
        obtain ⟨hC,hL⟩ := walk_history (k:=k) (i:=i) hc.chart hc.log
        exact ⟨hC,hL,walk_shape hc.matched hc.log hChart hProfile ho hLive hr (hc.shape hLive)⟩
  exact ⟨⟨hMatch,hGeo,hRest.1,hRest.2.1,hRest.2.2⟩,ha,hSub⟩

end IGBlueprint.Lib.N42_1StateInvariant

#print axioms IGBlueprint.Lib.N42_1StateInvariant.initial_good
#print axioms IGBlueprint.Lib.N42_1StateInvariant.good_step
