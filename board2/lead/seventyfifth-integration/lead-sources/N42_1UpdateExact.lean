import IGBlueprint.Lib.N42_1RecordAgreement
import IGBlueprint.Lib.N42_1FieldUpdate
import IGBlueprint.Lib.N42_1Connector

/-! On an actual retained flow prefix or real connector, all three
Borel update readers return the frozen curve, word and field. The
closed chart is composed on its actual domain. -/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
noncomputable section
open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1UpdateExact

open N42_1RecordUpdate N42_1RecordAgreement N42_1OutwardCode N42_1RecordOperations
open N42_1ChartRead InteractingSLE
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

variable {r : RecordCode} {c : Outward} {k : ℝ}

/-- A finite actual flow retains a closed stopped stage, including the
endpoint. The new curve and force labels are read on that same prefix. -/
theorem finite_flow_reads (hr : Matches r c) (a : Stage) (t : ℝ≥0) (θ : ℝ) (n u : Bool)
    (hW : Continuous a.W) (hV : ∀ s j, Continuous (a.V s j)) (hη : Continuous a.η)
    (h0 : a.W 0=0) (hc : ContinuousOn (a.zipChart t) (closure half))
    (hm : MapsTo (a.zipChart t) (closure half) (closure half))
    (he : ∀ z∈H, a.zipChart t (pt z)=pt (a.unzip t z)) :
    let e : WordEvent := ⟨θ,some (RootData.stopped a t),none,(t:ℝ≥0∞),n,u⟩
    let p : Input := (r,encodeEvent e)
    piece p=a.segment t ∧ nextWord k p=a.reword (c.state.turn k θ) t ∧
      (∀ z : K, nextChart p z=c.state.chart (a.zipChart t z)) ∧
      N42_1FieldUpdate.field k (p,c.state.h)=a.active k c.state.h t := by
  obtain ⟨hWs,hVs,hηs⟩ := N42_1StoppedRecord.continuous_stopped hW hV hη t
  have hdec := N42_1StageCode.decode_encode hWs hVs hηs
  let e : WordEvent := ⟨θ,some (RootData.stopped a t),none,(t:ℝ≥0∞),n,u⟩
  let p : Input := (r,encodeEvent e)
  have hs : stage p.2=RootData.stopped a t := hdec
  have hd : duration p=(t:ℝ≥0∞) := rfl
  have ht : time p=t := by simp [time,hd]
  have hknd : p.2.2.1.1=true := rfl
  have hturn : turn k p=c.state.turn k θ := by
    unfold turn SwitchState.turn previous
    rw [show p.2.1=θ from rfl,show p.1=r from rfl,hr.2.2.1,hr.2.2.2.2.1,decode_encodeWord]
  have hchart (z : K) : N42_1StageChartCode.chartCode (stage p.2) (time p) z=a.zipChart t z := by
    rw [hs,ht]
    exact N42_1StoppedRecord.chartCode_stopped_eq hW h0 t hc he z
  have hmaps (z : K) : N42_1StageChartCode.chartCode (stage p.2) (time p) z∈closure half := by
    rw [hchart]; exact hm z.2
  change piece p=_ ∧ nextWord k p=_ ∧ (∀ z : K, nextChart p z=_) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · unfold piece
    rw [hknd,if_pos rfl,hd,if_neg ENNReal.coe_ne_top,hs,ht]
    exact N42_1StoppedRecord.segment_stopped_eq hη t
  · unfold nextWord
    rw [hd,if_neg ENNReal.coe_ne_top,hknd,if_pos rfl,hs,ht,hturn]
    exact N42_1StoppedRecord.reword_stopped_eq hW hV _ t
  · intro z
    unfold nextChart
    rw [hd,if_neg ENNReal.coe_ne_top,hknd,if_pos rfl,compCode_eq hmaps]
    rw [show p.1=r from rfl]
    exact (hr.2.2.2.2.2.2 _).trans (congrArg c.state.chart (hchart z))
  · unfold N42_1FieldUpdate.field
    change (if duration p=⊤ then c.state.h else if p.2.2.1.1 then _ else _) = _
    rw [hd,if_neg ENNReal.coe_ne_top,hknd,if_pos rfl,ht,hs]
    exact N42_1FieldUpdate.field_of_stopped hW h0 t k c.state.h

/-- A full flow keeps the prior chart, word and active field, and reads
the complete generated path at infinite lifetime. -/
theorem infinite_flow_reads (hr : Matches r c) (a : Stage) (θ : ℝ) (n u : Bool)
    (hW : Continuous a.W) (hV : ∀ s j, Continuous (a.V s j)) (hη : Continuous a.η)
    (hg : a.generated) :
    let e : WordEvent := ⟨θ,some a,none,⊤,n,u⟩
    let p : Input := (r,encodeEvent e)
    piece p=a.path ∧ nextWord k p=c.state.w ∧
      (∀ z : K, nextChart p z=c.state.chart z) ∧ N42_1FieldUpdate.field k (p,c.state.h)=c.state.h := by
  let e : WordEvent := ⟨θ,some a,none,⊤,n,u⟩
  let p : Input := (r,encodeEvent e)
  have hs : stage p.2=a := N42_1StageCode.decode_encode hW hV hη
  have hd : duration p=⊤ := rfl
  have hknd : p.2.2.1.1=true := rfl
  change piece p=_ ∧ nextWord k p=_ ∧ (∀ z : K, nextChart p z=_) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · unfold piece
    rw [hknd,if_pos rfl,if_pos hd,hs]
    exact N42_1StageCurve.path_eq a hg
  · unfold nextWord
    rw [if_pos hd,show p.1=r from rfl]
    change decodeWord r.2.2.2.2.1=c.state.w
    rw [hr.2.2.2.2.1,decode_encodeWord]
  · intro z
    unfold nextChart
    rw [if_pos hd,show p.1=r from rfl]
    exact hr.2.2.2.2.2.2 z
  · unfold N42_1FieldUpdate.field
    exact if_pos hd

/-- The exact new root word when the observed real connector is finite. -/
theorem root_eq {w : Word} (hw : w.ordered) (k x : ℝ) :
    N42_1RootCode.root k w x=w.atNewRoot k x := by
  rw [N42_1RootCode.root_eq_steps hw,Word.atNewRoot,N42_1Connector.breaks_eq_marksF]
  rfl

/-- Finite connector applies a real translation to the same active field
and chart, rather than introducing an independent field. -/
theorem finite_walk_reads (hr : Matches r c) (θ : ℝ) (s : Side) (t : ℝ≥0) (n u : Bool)
    (ho : (c.state.turn k θ).ordered) :
    let x := s.sign*(t:ℝ)
    let e : WordEvent := ⟨θ,none,some s,(t:ℝ≥0∞),n,u⟩
    let p : Input := (r,encodeEvent e)
    piece p=linePiece 0 x ∧ nextWord k p=(c.state.turn k θ).atNewRoot k x ∧
      (∀ z : K, nextChart p z=c.state.chart (translate (x:ℂ) z)) ∧
      N42_1FieldUpdate.field k (p,c.state.h)=pullAdd hWin (fun z=>z+x) (fun _=>0) c.state.h := by
  let x := s.sign*(t:ℝ)
  let e : WordEvent := ⟨θ,none,some s,(t:ℝ≥0∞),n,u⟩
  let p : Input := (r,encodeEvent e)
  have hd : duration p=(t:ℝ≥0∞) := rfl
  have hs : side p.2=s := by cases s <;> rfl
  have hx : distance p=x := by unfold distance x; rw [hs,hd,ENNReal.coe_toReal]
  have hknd : p.2.2.1.1=false := rfl
  have hturn : turn k p=c.state.turn k θ := by
    unfold turn SwitchState.turn previous
    rw [show p.2.1=θ from rfl,show p.1=r from rfl,hr.2.2.1,hr.2.2.2.2.1,decode_encodeWord]
  change piece p=_ ∧ nextWord k p=_ ∧ (∀ z : K, nextChart p z=_) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · unfold piece
    rw [hknd,if_neg Bool.false_ne_true,hd,if_neg ENNReal.coe_ne_top,hx]
    exact linePiece_eq x
  · unfold nextWord
    rw [hd,if_neg ENNReal.coe_ne_top,hknd,if_neg Bool.false_ne_true,hx,hturn]
    exact root_eq ho k x
  · intro z
    unfold nextChart
    rw [hd,if_neg ENNReal.coe_ne_top,hknd,if_neg Bool.false_ne_true,hx,compCode_eq (translateCode_maps x)]
    rw [show p.1=r from rfl]
    exact hr.2.2.2.2.2.2 _
  · unfold N42_1FieldUpdate.field
    change (if duration p=⊤ then c.state.h else if p.2.2.1.1 then _ else _) = _
    rw [hd,if_neg ENNReal.coe_ne_top,hknd,if_neg Bool.false_ne_true,hx]
    exact (N42_1Translation.pullAdd_translate x 0 c.state.h).symm

/-- An infinite real connector keeps the prior field, force word and
chart, and reads the actual complete directed ray. -/
theorem infinite_walk_reads (hr : Matches r c) (θ : ℝ) (s : Side) (n u : Bool) :
    let e : WordEvent := ⟨θ,none,some s,⊤,n,u⟩
    let p : Input := (r,encodeEvent e)
    piece p=alongRay s ∧ nextWord k p=c.state.w ∧
      (∀ z : K, nextChart p z=c.state.chart z) ∧ N42_1FieldUpdate.field k (p,c.state.h)=c.state.h := by
  let e : WordEvent := ⟨θ,none,some s,⊤,n,u⟩
  let p : Input := (r,encodeEvent e)
  have hd : duration p=⊤ := rfl
  have hs : side p.2=s := by cases s <;> rfl
  have hknd : p.2.2.1.1=false := rfl
  change piece p=_ ∧ nextWord k p=_ ∧ (∀ z : K, nextChart p z=_) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · unfold piece
    rw [hknd,if_neg Bool.false_ne_true,if_pos hd,hs]
  · unfold nextWord
    rw [if_pos hd,show p.1=r from rfl]
    change decodeWord r.2.2.2.2.1=c.state.w
    rw [hr.2.2.2.2.1,decode_encodeWord]
  · intro z
    unfold nextChart
    rw [if_pos hd,show p.1=r from rfl]
    exact hr.2.2.2.2.2.2 z
  · unfold N42_1FieldUpdate.field
    exact if_pos hd

end IGBlueprint.Lib.N42_1UpdateExact

#print axioms IGBlueprint.Lib.N42_1UpdateExact.finite_flow_reads
#print axioms IGBlueprint.Lib.N42_1UpdateExact.infinite_flow_reads
#print axioms IGBlueprint.Lib.N42_1UpdateExact.root_eq
#print axioms IGBlueprint.Lib.N42_1UpdateExact.finite_walk_reads

#print axioms IGBlueprint.Lib.N42_1UpdateExact.infinite_walk_reads
