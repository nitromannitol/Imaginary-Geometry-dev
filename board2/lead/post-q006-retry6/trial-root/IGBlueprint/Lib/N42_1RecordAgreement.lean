import IGBlueprint.Lib.N42_1RecordAgreementBase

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

#print axioms IGBlueprint.Lib.N42_1RecordAgreement.matches_push
