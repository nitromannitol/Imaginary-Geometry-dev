import IGBlueprint.Lib.N42_1ReplayInvariant
import IGBlueprint.Lib.N42_1EventExact

/-! Apply the affine replay invariant to the actual finite active or
inactive event selected at the current record. Infinite completion
requires no next live-field assertion. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ShapeStep
open N42_1OutwardCode N42_1RecordAgreement N42_1RecordUpdate N42_1Replay
open N42_1ReplayInvariant N42_1ChartAffine N42_1ExecuteExact N42_1FlowAdvance
open N42_1LiveChart N42_1StepGeometry N42_1Iteration N42_1EventRead N42_1EventExact
open N42_1SampleGeometry

/-- The actual finite flow event reads the same closed-stage pullback
for every input field under the fixed prior record. -/
theorem flow_shape {k : ℝ} {b : Steps} {c : Outward} {p : State} {i : BoundaryTurn}
    (hr : StateMatches p c) (hl : ∀ e∈c.log,continuousEvent e)
    (hc : LiveChart c.state.toCursor) (hp : N42_1RayProfile.Profile c.state.toCursor)
    (ho : (c.state.turn k i.θ).ordered) (hRun : c.state.runs k i.θ)
    (hShape : ReplayShape k b p.1 c) (hRead : FlowReads c k i)
    (hLive : (c.flow k i).state.done=false) :
    ReplayShape k b (execute k i p).1 (c.flow k i) := by
  let a := c.state.strand k i.θ
  let τ := i.test c.log a
  let t := min τ a.life
  let T := t.toNNReal
  let d := c.flow k i
  have hfin : t≠⊤ := by
    intro he
    change decide (t=⊤)=false at hLive
    simp [he] at hLive
  obtain ⟨hW,hV,hη,h0,hg,_,hF⟩ := hRead
  have hE : event k i p=encodeEvent ⟨i.θ,some (RootData.stopped a T),none,(T:ℝ≥0∞),
      decide (a.life≤τ),decide (τ≤a.life)⟩ := by
    rw [event_flow hr.1 hRun.1 ho hRun,flowEvent_eq hr.1 hr.2 hl hW hV hη]
    rw [if_neg hfin,ENNReal.coe_toNNReal hfin]
  obtain ⟨hWs,hVs,hηs⟩ := N42_1StoppedRecord.continuous_stopped hW hV hη T
  have hDec : stage (event k i p)=RootData.stopped a T := by
    rw [hE]
    exact N42_1StageCode.decode_encode hWs hVs hηs
  have hDur : duration (p.1,event k i p)=(T:ℝ≥0∞) := by rw [hE];rfl
  have hKind : (event k i p).2.1.1=true := by rw [hE];rfl
  obtain ⟨hd,hi,hm,hb⟩ := flow_affine hW h0 k T
  have hAffine (g : HField) : eventField k b (event k i p,g)=
      pullAdd hWin (a.unzip T) (fun z=>chi k*N37_3.logTerm a.toDrive.realDriver T z) g := by
    rw [eventField_eq k b p.1]
    unfold N42_1FieldUpdate.field
    rw [hDur,if_neg ENNReal.coe_ne_top,hKind,if_pos rfl,
      show time (p.1,event k i p)=T by simp [time,hDur],hDec]
    exact N42_1FieldUpdate.field_of_stopped hW h0 T k g
  have hChart : d.state.chart=c.state.chart∘a.zipChart T := by
    dsimp [d,Outward.flow,Outward.push,SwitchState.advance,a,τ,t,T]
    rw [if_neg hfin]
  have hNew : EqOn (localCoord d.state.chart) (localCoord c.state.chart∘a.unzip T) H := by
    intro z hz
    rw [hChart]
    change value (c.state.chart (a.zipChart T (pt z)))=value (c.state.chart (pt (a.unzip T z)))
    rw [(hF hfin).2.2.2.2 z hz]
  exact append_shape hShape hc hp (event k i p) hd hi hm hb hAffine hNew

/-- The actual finite connector is exactly a real translation, which
contributes zero to the unshifted affine correction. -/
theorem walk_shape {k : ℝ} {b : Steps} {c : Outward} {p : State} {i : BoundaryTurn}
    (hr : StateMatches p c) (hl : ∀ e∈c.log,continuousEvent e)
    (hc : LiveChart c.state.toCursor) (hp : N42_1RayProfile.Profile c.state.toCursor)
    (ho : (c.state.turn k i.θ).ordered) (hOld : c.state.done=false) (hRun : ¬c.state.runs k i.θ)
    (hShape : ReplayShape k b p.1 c) (hLive : (c.goAlong k i).state.done=false) :
    ReplayShape k b (execute k i p).1 (c.goAlong k i) := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  let τ := i.walk c.log s
  let t := min τ L
  let y := s.sign*t.toReal
  let d := c.goAlong k i
  have hfin : t≠⊤ := by
    intro h
    change decide (t=⊤)=false at hLive
    simp [h] at hLive
  have he : event k i p=encodeEvent ⟨i.θ,none,some s,t,decide (L≤τ),decide (τ≤L)⟩ := by
    rw [event_walk hr.1 hOld ho hRun]
    exact walkEvent_eq hr.1 hl
  have hD : duration (p.1,event k i p)=t := by rw [he];rfl
  have hKind : (event k i p).2.1.1=false := by rw [he];rfl
  have hS : side (event k i p)=s := by rw [he];cases s <;> rfl
  have hY : distance (p.1,event k i p)=y := by simp only [distance,hS,hD,y]
  let f (z : ℂ) := z+y
  have hd : DifferentiableOn ℂ f H := (differentiable_id.add_const _).differentiableOn
  have hi : InjOn f H := fun _ _ _ _ h=>add_right_cancel h
  have hm : MapsTo f H H := by intro z hz;change 0<(z+(y:ℂ)).im;change 0<z.im at hz;simpa using hz
  have hField (g : HField) : eventField k b (event k i p,g)=pullAdd hWin f (fun _=>0) g := by
    rw [eventField_eq k b p.1]
    unfold N42_1FieldUpdate.field
    rw [hD,if_neg hfin,hKind,if_neg Bool.false_ne_true]
    try dsimp only
    rw [hY,←N42_1Translation.pullAdd_translate]
  have hChart : d.state.chart=c.state.chart∘translate (y:ℂ) := by
    dsimp [d,Outward.goAlong,Outward.push,w,s,L,τ,t,y]
    rw [if_neg hfin]
  have hNew : EqOn (localCoord d.state.chart) (localCoord c.state.chart∘f) H := by
    intro z hz
    rw [hChart]
    rfl
  exact append_shape hShape hc hp (event k i p) hd hi hm (InnerProductSpace.harmonicOnNhd_const (0:ℝ)) hField hNew

end IGBlueprint.Lib.N42_1ShapeStep

#print axioms IGBlueprint.Lib.N42_1ShapeStep.flow_shape
#print axioms IGBlueprint.Lib.N42_1ShapeStep.walk_shape
