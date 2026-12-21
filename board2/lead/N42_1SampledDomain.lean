import IGBlueprint.Lib.N42_1RefinedDomain
import IGBlueprint.Lib.N42_1AdvanceFlow
import IGBlueprint.Lib.N42_1StepGeometry

/-! At a fixed prior actual live chart, the genuine normalized sample
supplies the exact local piece and physical joined trace used by the
new Borel record, for both infinite and finite closed horizons. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
open SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N42_1SampledDomain
open N42_1RecordAgreement N42_1RecordUpdate N42_1OutwardCode N42_1EventRead
open N42_1AdvanceFlow N42_1RefinedDomain N42_1FlowAdvance N42_1SampleGeometry
open N42_1StepGeometry N42_1ExecuteExact N42_1LiveChart N42_1FreshJoin N42_1LaunchSpec

/-- The geometry of a retained stage depends on the actual chart,
word and path, with the current field replaced by the normalized
sample on this very prior-record fiber. -/
theorem sampled_piece {k : ℝ} {c : Outward} {r : RecordCode} {i : BoundaryTurn}
    (hr : Matches r c) (hC : LiveChart c.state.toCursor)
    (g : HField) (ha : FlowGood k c.state i.θ (N42_1SampleClosed.sample k (turnWord k i r) (g))) :
    let Z := N42_1SampleClosed.event k (turnWord k i r) (i.test (decodeLog r.1)) g
    let q := N42_1LaunchClosedLaw.curve Z
    (∀ e∈c.log,continuousEvent e)→q.trace⊆closure half ∧ c.state.past.finish=(q.map c.state.chart).start := by
  let w := turnWord k i r
  let a := N42_1SampleClosed.sample k w g
  let τ := i.test (decodeLog r.1) a
  let t := min τ a.life
  let Z := N42_1SampleClosed.event k w (i.test (decodeLog r.1)) g
  let q := N42_1LaunchClosedLaw.curve Z
  let x : SwitchState := {c.state with h:=shift g (-(i.θ*chi k))}
  let d : Outward := {c with state:=x}
  have hturn : d.state.turn k i.θ=w := (turn_matches (k:=k) (i:=i) hr).symm
  have hSample : d.state.strand k i.θ=a := by
    unfold SwitchState.strand
    rw [hturn]
    change sampleStage (k,w,shift (shift g (-(i.θ*chi k))) (i.θ*chi k))=_
    rw [N21_2.shift_shift_window,neg_add_cancel,N21_2.shift_zero_window]
    rfl
  have hGood : FlowGood k d.state i.θ (d.state.strand k i.θ) := by rw [hSample];exact ha
  have hRead := flowReads (c:=d) hC hGood
  intro hLog
  have hL : decodeLog r.1=c.log := by rw [hr.1,decode_encodeLog _ hLog]
  have ht : min (i.test d.log (d.state.strand k i.θ)) (d.state.strand k i.θ).life=t := by rw [hSample];simp [t,τ,d,hL]
  have hW := ha.1.1.1
  have hη := N4_3Start.eta_continuous ha.1.2.1
  have hgen := ha.1.2.1
  have hZ := sampled_stage_eq k w (i.test (decodeLog r.1)) g
  have hLife := sampled_life_eq k w (i.test (decodeLog r.1)) g
  have ht' : N42_1SampleClosed.cap k w (i.test (decodeLog r.1)) g=t := rfl
  by_cases hTop : t=⊤
  · have hQ : q=a.path := by
      unfold q N42_1LaunchClosedLaw.curve N42_1ClosedCurveLaw.recordedCurve
      rw [hLife,ht',if_pos hTop,hZ]
      unfold N42_1SampleClosed.retained
      rw [ht',if_pos hTop,N42_1StageCurve.path_eq a hgen]
    rw [hQ]
    have hh := hRead.2.2.2.2.2.1 (ht.trans hTop)
    simpa only [hSample] using hh
  · have hQ : q=a.segment t.toNNReal := by
      unfold q N42_1LaunchClosedLaw.curve N42_1ClosedCurveLaw.recordedCurve
      rw [hLife,ht',if_neg hTop,hZ]
      unfold N42_1SampleClosed.retained
      rw [ht',if_neg hTop,N42_1StoppedRecord.segment_stopped_eq hη]
    rw [hQ]
    have hf := hRead.2.2.2.2.2.2 (fun h=>hTop (ht.symm.trans h))
    rw [ht,hSample] at hf
    exact ⟨hf.1,hf.2.1⟩

/-- The new physical trace and its complement are the literal updated
record's own trace and the conformal image of the sampled complement. -/
theorem sampled_domain {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hperm : b.permits k u) {c : Outward} {r : RecordCode} {i : BoundaryTurn} (hi : i∈u)
    (hr : Matches r c) (hc : Geometry k b u c) (hLive : c.state.done=false)
    (hLog : ∀ e∈c.log,continuousEvent e) (hw : (turnWord k i r).ready)
    {C D : Window} (hf : IsConformalBijection (localCoord c.state.chart) hWin C)
    (hOld : H\c.state.past.finiteTrace=points C∪points D) (hDis : Disjoint (points C) (points D)) :
    ∀ᵐ g∂(turnWord k i r).field k,
      let Z := N42_1SampleClosed.event k (turnWord k i r) (i.test (decodeLog r.1)) g
      (N4_5K.offTr (update k (r,embed i Z)).2.2.2.1 : Set ℂ) =
        (localCoord c.state.chart) '' (N4_5K.offTr (N42_1LaunchClosedLaw.curve Z):Set ℂ)∪points D := by
  obtain ⟨hC,hProfile,_,hWord,hHeight⟩ := hc.live hLive
  have hW := turn_matches (k:=k) (i:=i) hr
  have hR := ae_sample_geometry hk hperm hi hProfile hHeight hWord (hW ▸ hw)
  rw [←hW] at hR
  filter_upwards [hR] with g hg
  let Z := N42_1SampleClosed.event k (turnWord k i r) (i.test (decodeLog r.1)) g
  let q := N42_1LaunchClosedLaw.curve Z
  obtain ⟨hq,hJoin⟩ := sampled_piece hr hC g hg hLog
  have hPiece : piece (r,embed i Z)=q := by
    simp only [piece,embed,q,N42_1LaunchClosedLaw.curve,N42_1ClosedCurveLaw.recordedCurve,
      N42_1LaunchClosedLaw.stage,stage,duration,time,if_true]
  have hNew : (update k (r,embed i Z)).2.2.2.1.trace=c.state.past.trace∪c.state.chart '' q.trace := by
    rw [show (update k (r,embed i Z)).2.2.2.1=(update 0 (r,embed i Z)).2.2.2.1 from rfl,
      joined_eq hr hC.continuous hPiece hq hJoin,N42_1JoinGeometry.trace_join hJoin,N19_2.trace_map_eq hq hC.continuous]
  exact refined_domain hC hProfile hf hOld hDis hq hNew

end IGBlueprint.Lib.N42_1SampledDomain

#print axioms IGBlueprint.Lib.N42_1SampledDomain.sampled_piece
#print axioms IGBlueprint.Lib.N42_1SampledDomain.sampled_domain
