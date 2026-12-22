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
open N42_1InfiniteGeometry N42_1Sampler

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
  -- The decoded sample is the stage recorded here; the raw sampler agrees with it only
  -- almost everywhere, so the endpoint facts are proved on the decoded stage itself.
  intro _ _ _
  have hgen : a.generated := ha.1.2.1
  have hη := N4_3Start.eta_continuous hgen
  have hZ := sampled_stage_eq k w (i.test (decodeLog r.1)) g
  have hLife := sampled_life_eq k w (i.test (decodeLog r.1)) g
  have ht' : N42_1SampleClosed.cap k w (i.test (decodeLog r.1)) g=t := rfl
  suffices h : q.start=realPt 0 ∧ q.trace⊆closure half by
    exact ⟨h.2,by rw [(mapped_ends h.2 hC.continuous).1,h.1];exact hC.tip.symm⟩
  by_cases hTop : t=⊤
  · have hQ : q=a.path := by
      unfold q N42_1LaunchClosedLaw.curve N42_1ClosedCurveLaw.recordedCurve
      rw [hLife,ht',if_pos hTop,hZ]
      unfold N42_1SampleClosed.retained
      rw [ht',if_pos hTop,N42_1StageCurve.path_eq a hgen]
    have hL : a.life=⊤ := top_unique (hTop.symm.le.trans (min_le_right _ _))
    obtain ⟨hStart,_,htr,_,_⟩ := infinite_geometry hgen ha.2.2.2.1 hL
    rw [hQ]
    exact ⟨hStart,htr⟩
  · have hQ : q=a.segment t.toNNReal := by
      unfold q N42_1LaunchClosedLaw.curve N42_1ClosedCurveLaw.recordedCurve
      rw [hLife,ht',if_neg hTop,hZ]
      unfold N42_1SampleClosed.retained
      rw [ht',if_neg hTop,N42_1StoppedRecord.segment_stopped_eq hη]
    have hTl : (t.toNNReal:ℝ≥0∞)≤a.life := (ENNReal.coe_toNNReal hTop).trans_le (min_le_right _ _)
    rw [hQ]
    by_cases hT : t.toNNReal=0
    · have hTrace : (a.segment t.toNNReal).trace={pt 0} := by
        rw [hT,StrongMarkov.segment_zero hgen,StrongMarkov.trace_c0]
      have hTr : (a.segment t.toNNReal).trace⊆closure half := by
        rw [hTrace];exact singleton_subset_iff.2 (N1_1.pt_mem_cl (by simp))
      exact ⟨mem_singleton_iff.1 (hTrace ▸ N9_8.run_mem_trace (a.segment t.toNNReal) (0:unitInterval)),hTr⟩
    · obtain ⟨hStart,_,hTr,_,_,_⟩ := N42_1SegmentGeometry.finite_piece ha (pos_iff_ne_zero.2 hT) hTl
      exact ⟨hStart,hTr⟩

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
  have hEq := N42_1SampleClosed.sample_eq_actual (P:=(turnWord k i r).field k)
    (X:=fun g=>sampleStage (k,turnWord k i r,g)) (h:=id) (show ordinary k from ⟨hk.1,hk.2.le⟩) hw
    ⟨((sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk
      measurable_id))).prodMk measurable_id).aemeasurable,
      sampler_pair_law (show ordinary k from ⟨hk.1,hk.2.le⟩) hw⟩
    (hR.mono fun _ h=>⟨by have h1:=h.1.1; rw [←hW] at h1; exact h1,h.1.2.1⟩)
  filter_upwards [hR,hEq] with g hg0 he
  have he' : N42_1SampleClosed.sample k (turnWord k i r) g=sampleStage (k,turnWord k i r,g) := he
  have hg : FlowGood k c.state i.θ (N42_1SampleClosed.sample k (turnWord k i r) g) := by
    rw [he'];exact hg0
  let Z := N42_1SampleClosed.event k (turnWord k i r) (i.test (decodeLog r.1)) g
  let q := N42_1LaunchClosedLaw.curve Z
  obtain ⟨hq,hJoin⟩ := sampled_piece hr hC g hg hLog
  have hPiece : piece (r,embed i Z)=q := by
    simp only [piece,embed,q,N42_1LaunchClosedLaw.curve,N42_1ClosedCurveLaw.recordedCurve,
      N42_1LaunchClosedLaw.stage,stage,duration,time,if_true]
    split_ifs <;> rfl
  have hNew : (update k (r,embed i Z)).2.2.2.1.trace=c.state.past.trace∪c.state.chart '' q.trace := by
    have hU : ∀ p : Input,(update k p).2.2.2.1=(update 0 p).2.2.2.1 := fun _ => by simp only [update]
    rw [hU,
      joined_eq hr hC.continuous hPiece hq hJoin,N42_1JoinGeometry.trace_join hJoin,N19_2.trace_map_eq hq hC.continuous]
  exact refined_domain hC hProfile hf hOld hDis hq hNew

end IGBlueprint.Lib.N42_1SampledDomain

#print axioms IGBlueprint.Lib.N42_1SampledDomain.sampled_piece
#print axioms IGBlueprint.Lib.N42_1SampledDomain.sampled_domain
