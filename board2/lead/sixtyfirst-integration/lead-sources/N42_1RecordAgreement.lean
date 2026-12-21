import IGBlueprint.Lib.N42_1RecordUpdate
import IGBlueprint.Lib.N42_1StoppedRecord
import IGBlueprint.Lib.N42_1FieldUpdate

/-! Exact agreement of the Borel code with the literal outward record,
including the masked chart and the whole directed path. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordAgreement

open N42_1RecordUpdate N42_1OutwardCode N42_1ChartRead N42_1RecordOperations
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The code keeps the actual history and the continuous closed chart. -/
def Matches (r : RecordCode) (c : Outward) : Prop :=
  r.1=encodeLog c.log ∧ r.2.1=c.index ∧ r.2.2.1=c.state.last ∧
    r.2.2.2.1=c.state.past ∧ r.2.2.2.2.1=encodeWord c.state.w ∧
    r.2.2.2.2.2.1=c.state.done ∧ ∀ z : K, r.2.2.2.2.2.2 z = c.state.chart z

/-- On a literal continuous history this code decodes the entire
observable frozen record, including the masked chart. -/
theorem info_eq {r : RecordCode} {c : Outward} (h : Matches r c)
    (hc : ∀ e ∈ c.log, continuousEvent e) : decodeInfo r = c.info := by
  obtain ⟨hl,hi,ht,hp,hw,hd,hF⟩ := h
  unfold decodeInfo Outward.info Cursor.record
  rw [hl,decode_encodeLog _ hc,hi,ht,hp,hw,decode_encodeWord,hd]
  have he : eval r.2.2.2.2.2.2 = fun z => if z∈closure half then c.state.chart z else pole := by
    funext z
    by_cases hz : z ∈ closure half
    · rw [eval,dif_pos hz,if_pos hz]
      exact hF ⟨z,hz⟩
    · simp [eval,hz]
  rw [he]

/-- The prior chart evaluated on its domain has its original values. -/
theorem map_piece_eq {r : RecordCode} {c : Outward} (h : Matches r c)
    (hc : ContinuousOn c.state.chart (closure half)) {q : Curve} (hq : q.trace ⊆ closure half) :
    mapCurve (previous r).2.2 q = q.map c.state.chart :=
  mapCurve_eq hc h.2.2.2.2.2.2 hq

/-- If the literal new path is obtained by a matching directed join,
the code's path coordinate is exactly that join. -/
theorem joined_eq {r : RecordCode} {c : Outward} (hr : Matches r c)
    (hc : ContinuousOn c.state.chart (closure half)) {e : EventCode} {q : Curve}
    (he : piece (r,e)=q) (hq : q.trace ⊆ closure half)
    (hjoin : c.state.past.finish = (q.map c.state.chart).start) :
    (update 0 (r,e)).2.2.2.1 = c.state.past.join (q.map c.state.chart) := by
  change N1_1J.joinC ((previous r).1,mapCurve (previous r).2.2 (piece (r,e))) = _
  rw [he,map_piece_eq hr hc hq,show (previous r).1=c.state.past from hr.2.2.2.1,
    N1_1J.joinC_eq_join hjoin]

/-- Appending the already observed new event retains exactly the full log. -/
theorem appended_eq {r : RecordCode} {c : Outward} (hr : Matches r c) (e : WordEvent) :
    append (r,encodeEvent e)=encodeLog (c.log ++ [e]) := by
  unfold append encodeLog
  rw [hr.1]
  unfold encodeLog
  rw [N42_1ListCode.decode_code,List.map_append,List.map_cons,List.map_nil]

/-- An actual literal push satisfies the same record update as the Borel
transition whenever the finite/infinite piece, word, and chart have the
literal geometric readings. -/
set_option maxHeartbeats 2000000 in
theorem matches_push {r : RecordCode} {c : Outward} (hr : Matches r c) (k : ℝ)
    (d : SwitchState) (i : BoundaryTurn) (a : Option Stage) (side : Option Side) (τ L : ℝ≥0∞)
    (hc : ContinuousOn c.state.chart (closure half))
    (q : Curve) (hq : q.trace ⊆ closure half) (hj : c.state.past.finish = (q.map c.state.chart).start)
    (hd : d.past = c.state.past.join (q.map c.state.chart))
    (hθ : d.last=i.θ)
    (he : let e : WordEvent := ⟨i.θ,a,side,min τ L,decide (L≤τ),decide (τ≤L)⟩
      piece (r,encodeEvent e) = q ∧ nextWord k (r,encodeEvent e)=d.w ∧
        ∀ z : K, nextChart (r,encodeEvent e) z = d.chart z) :
    let e : WordEvent := ⟨i.θ,a,side,min τ L,decide (L≤τ),decide (τ≤L)⟩
    Matches (update k (r,encodeEvent e)) (c.push d i a side τ L) := by
  let e : WordEvent := ⟨i.θ,a,side,min τ L,decide (L≤τ),decide (τ≤L)⟩
  obtain ⟨he,hw,hF⟩ := he
  change Matches (update k (r,encodeEvent e)) (c.push d i a side τ L)
  simp only [Matches,update,Outward.push]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact appended_eq hr e
  · change (if e.used then r.2.1+1 else r.2.1) = if τ≤L then c.index+1 else c.index
    rw [hr.2.1]
    simp [e]
  · change i.θ=d.last
    exact hθ.symm
  · change (update 0 (r,encodeEvent e)).2.2.2.1 = d.past
    rw [joined_eq hr hc he hq hj,hd]
  · exact congrArg encodeWord hw
  · rfl
  · exact hF

end IGBlueprint.Lib.N42_1RecordAgreement

#print axioms IGBlueprint.Lib.N42_1RecordAgreement.info_eq
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.matches_push
