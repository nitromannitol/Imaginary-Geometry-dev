import IGBlueprint.Lib.N42_1EventExact
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1Iteration

/-! The coded iteration is the literal finite outward procedure when the
actual stage and current closed chart satisfy their geometric readings. -/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ExecuteExact

open N42_1OutwardCode N42_1RecordAgreement N42_1RecordUpdate N42_1EventExact N42_1UpdateExact
open N42_1ChartRead N42_1Iteration N42_1EventRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The finite code agrees with both the disclosed record and the active
unshifted field, for the actual sample. -/
def StateMatches (p : State) (c : Outward) : Prop := Matches p.1 c ∧ p.2=c.state.h

variable {k : ℝ} {i : BoundaryTurn} {p : State} {c : Outward}

/-- Geometric reads at the actual finite and infinite flow cuts. -/
def FlowReads (c : Outward) (k : ℝ) (i : BoundaryTurn) : Prop :=
  let a := c.state.strand k i.θ
  let t := min (i.test c.log a) a.life
  Continuous a.W ∧ (∀ s j,Continuous (a.V s j)) ∧ Continuous a.η ∧ a.W 0=0 ∧ a.generated ∧
  (t=⊤ → a.path.trace⊆closure half ∧ c.state.past.finish=(a.path.map c.state.chart).start) ∧
  (t≠⊤ → let T := t.toNNReal;
    (a.segment T).trace⊆closure half ∧ c.state.past.finish=((a.segment T).map c.state.chart).start ∧
    ContinuousOn (a.zipChart T) (closure half) ∧ MapsTo (a.zipChart T) (closure half) (closure half) ∧
    ∀ z∈H, a.zipChart T (pt z)=pt (a.unzip T z))

/-- The active update agrees at the actual observed cut, preserving the
same original flow and the closed-horizon record. -/
theorem execute_flow (hr : StateMatches p c) (hl : ∀ e∈c.log,continuousEvent e)
    (hc : ContinuousOn c.state.chart (closure half)) (ho : (c.state.turn k i.θ).ordered)
    (hrun : c.state.runs k i.θ) (hreads : FlowReads c k i) :
    StateMatches (execute k i p) (c.flow k i) := by
  let a := c.state.strand k i.θ
  let τ := i.test c.log a
  let t := min τ a.life
  let b := if t=⊤ then a else RootData.stopped a t.toNNReal
  let d := c.state.advance k (i.θ,fun _ _=>τ) a
  obtain ⟨hW,hV,hη,h0,hg,hfull,hfinite⟩ := hreads
  have he : N42_1EventRead.event k i p=encodeEvent ⟨i.θ,some b,none,t,decide (a.life≤τ),decide (τ≤a.life)⟩ := by
    rw [event_flow hr.1 hrun.1 ho hrun]
    exact flowEvent_eq hr.1 hr.2 hl hW hV hη
  change Matches (update k (p.1,N42_1EventRead.event k i p)) (c.push d i (some b) none τ a.life) ∧
    N42_1FieldUpdate.field k ((p.1,N42_1EventRead.event k i p),p.2)=(c.push d i (some b) none τ a.life).state.h
  rw [he,hr.2]
  by_cases ht : t=⊤
  · have hb : b=a := if_pos ht
    have hd : d=⟨c.state.complete a.path,i.θ,c.state.record++[(i.θ,a)]⟩ := by
      unfold d SwitchState.advance
      change (if t=⊤ then _ else _)=_
      rw [if_pos ht]
    obtain ⟨htr,hjoin⟩ := hfull ht
    have hread := infinite_flow_reads (k:=k) hr.1 a i.θ (decide (a.life≤τ)) (decide (τ≤a.life)) hW hV hη hg
    refine ⟨?_,?_⟩
    · apply matches_push hr.1 k d i (some b) none τ a.life hc a.path htr hjoin
      · rw [hd]
        rfl
      · rw [hd]
      · change piece (p.1,encodeEvent ⟨i.θ,some b,none,t,_,_⟩)=a.path ∧ _
        rw [hb,ht,hd]
        try rw [show min τ a.life=⊤ from ht]
        exact ⟨hread.1,hread.2.1,hread.2.2.1⟩
    · rw [hb,ht,hd]
      exact hread.2.2.2
  · let T := t.toNNReal
    have hT : (T:ℝ≥0∞)=t := ENNReal.coe_toNNReal ht
    have hb : b=RootData.stopped a T := if_neg ht
    have hd : d=⟨⟨c.state.chart∘a.zipChart T,a.reword (c.state.turn k i.θ) T,a.active k c.state.h T,
        c.state.past.join ((a.segment T).map c.state.chart),decide (a.life≤τ)⟩,i.θ,
        c.state.record++[(i.θ,RootData.stopped a T)]⟩ := by
      unfold d SwitchState.advance
      change (if t=⊤ then _ else _)=_
      rw [if_neg ht]
    obtain ⟨htr,hjoin,hchart,hmaps,himage⟩ := hfinite ht
    have hread := finite_flow_reads (k:=k) hr.1 a T i.θ (decide (a.life≤τ)) (decide (τ≤a.life)) hW hV hη h0 hchart hmaps himage
    refine ⟨?_,?_⟩
    · apply matches_push hr.1 k d i (some b) none τ a.life hc (a.segment T) htr hjoin
      · rw [hd]
      · rw [hd]
      · change piece (p.1,encodeEvent ⟨i.θ,some b,none,t,_,_⟩)=a.segment T ∧ _
        rw [hb,←hT,hd]
        try rw [show min τ a.life=(T:ℝ≥0∞) from hT.symm]
        exact ⟨hread.1,hread.2.1,hread.2.2.1⟩
    · rw [hb,←hT,hd]
      exact hread.2.2.2

/-- Geometric readings of the literal real connector. -/
def WalkReads (c : Outward) (k : ℝ) (i : BoundaryTurn) : Prop :=
  let s := Outward.forward (c.state.turn k i.θ) i.atTie
  let t := min (i.walk c.log s) (Outward.lengthToVertex (c.state.turn k i.θ) s)
  (t=⊤ → (alongRay s).trace⊆closure half ∧ c.state.past.finish=((alongRay s).map c.state.chart).start) ∧
  (t≠⊤ → let d := linePiece 0 (s.sign*t.toReal);
    d.trace⊆closure half ∧ c.state.past.finish=(d.map c.state.chart).start)

/-- The inactive update agrees at both the finite translated connector
and the full infinite ray. -/
theorem execute_walk (hr : StateMatches p c) (hl : ∀ e∈c.log,continuousEvent e)
    (hc : ContinuousOn c.state.chart (closure half)) (ho : (c.state.turn k i.θ).ordered)
    (hdone : c.state.done=false) (hrun : ¬c.state.runs k i.θ) (hreads : WalkReads c k i) :
    StateMatches (execute k i p) (c.goAlong k i) := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  let τ := i.walk c.log s
  let t := min τ L
  let x := s.sign*t.toReal
  let d : Cursor := if t=⊤ then c.state.complete (alongRay s) else
    ⟨c.state.chart∘translate x,w.atNewRoot k x,pullAdd hWin (fun z : ℂ=>z+x) (fun _=>0) c.state.h,
    c.state.past.join ((linePiece 0 x).map c.state.chart),false⟩
  let e : WordEvent := ⟨i.θ,none,some s,t,decide (L≤τ),decide (τ≤L)⟩
  have he : N42_1EventRead.event k i p=encodeEvent e := by
    rw [event_walk hr.1 hdone ho hrun]
    exact walkEvent_eq hr.1 hl
  obtain ⟨hfull,hfinite⟩ := hreads
  change Matches (update k (p.1,N42_1EventRead.event k i p)) (c.push ⟨d,i.θ,c.state.record⟩ i none (some s) τ L) ∧
    N42_1FieldUpdate.field k ((p.1,N42_1EventRead.event k i p),p.2)=(c.push ⟨d,i.θ,c.state.record⟩ i none (some s) τ L).state.h
  rw [he,hr.2]
  by_cases ht : t=⊤
  · have hd : d=c.state.complete (alongRay s) := if_pos ht
    obtain ⟨htr,hjoin⟩ := hfull ht
    have hread := infinite_walk_reads (k:=k) hr.1 i.θ s (decide (L≤τ)) (decide (τ≤L))
    refine ⟨?_,?_⟩
    · apply matches_push hr.1 k ⟨d,i.θ,c.state.record⟩ i none (some s) τ L hc (alongRay s) htr hjoin
      · rw [hd]
        rfl
      · rfl
      · change piece (p.1,encodeEvent e)=alongRay s ∧ _
        unfold e
        rw [ht,hd]
        try rw [show min τ L=⊤ from ht]
        exact ⟨hread.1,hread.2.1,hread.2.2.1⟩
    · unfold e
      rw [ht,hd]
      exact hread.2.2.2
  · let T := t.toNNReal
    have hT : (T:ℝ≥0∞)=t := ENNReal.coe_toNNReal ht
    have hMin : (T:ℝ≥0∞)=min τ L := hT
    have hx : x=s.sign*(T:ℝ) := by unfold x T; rfl
    have hd : d=⟨c.state.chart∘translate x,w.atNewRoot k x,pullAdd hWin (fun z : ℂ=>z+x) (fun _=>0) c.state.h,
        c.state.past.join ((linePiece 0 x).map c.state.chart),false⟩ := if_neg ht
    obtain ⟨htr,hjoin⟩ := hfinite ht
    have hread := finite_walk_reads (k:=k) hr.1 i.θ s T (decide (L≤τ)) (decide (τ≤L)) ho
    refine ⟨?_,?_⟩
    · apply matches_push hr.1 k ⟨d,i.θ,c.state.record⟩ i none (some s) τ L hc (linePiece 0 x) htr hjoin
      · rw [hd]
      · rfl
      · change piece (p.1,encodeEvent e)=linePiece 0 x ∧ nextWord k (p.1,encodeEvent e)=d.w ∧
          ∀ z : K,nextChart (p.1,encodeEvent e) z=d.chart z
        have heT : e=⟨i.θ,none,some s,(T:ℝ≥0∞),decide (L≤τ),decide (τ≤L)⟩ := by
          unfold e
          rw [hT]
        rw [heT,hd,hx]
        exact ⟨hread.1,hread.2.1,hread.2.2.1⟩
    · have heT : e=⟨i.θ,none,some s,(T:ℝ≥0∞),decide (L≤τ),decide (τ≤L)⟩ := by
        unfold e
        rw [hT]
      rw [heT,hd,hx]
      exact hread.2.2.2

/-- At each live stage the coded and literal branching rules agree,
using regularity and the actual next closed geometry only for the
selected instruction. -/
theorem step_matches {u : BoundaryPlan} (hr : StateMatches p c)
    (hl : ∀ e∈c.log,continuousEvent e) (hc : ContinuousOn c.state.chart (closure half))
    (h : ∀ i, u[c.index]?=some i → ¬c.ended u → (c.state.turn k i.θ).ordered ∧
      (c.state.runs k i.θ → FlowReads c k i) ∧ (¬c.state.runs k i.θ → WalkReads c k i)) :
    StateMatches (N42_1Iteration.step k u p) (Outward.step k u c) := by
  have he := ended_iff (u:=u) hr.1
  by_cases hend : c.ended u
  · rw [N42_1Iteration.step,if_pos (he.2 hend),Outward.step,if_pos hend]
    exact hr
  · unfold N42_1Iteration.step Outward.step
    rw [if_neg (fun hp=>hend (he.1 hp)),if_neg hend,hr.1.2.1]
    unfold atIndex
    cases hi : u[c.index]? with
    | none => exact hr
    | some i =>
      obtain ⟨ho,hf,hw⟩ := h i hi hend
      by_cases hrun : c.state.runs k i.θ
      · dsimp only
        rw [if_pos hrun]
        exact execute_flow hr hl hc ho hrun (hf hrun)
      · dsimp only
        rw [if_neg hrun]
        have hd : c.state.done=false := by
          cases hh : c.state.done with
          | false => rfl
          | true => exact (hend (Or.inl hh)).elim
        exact execute_walk hr hl hc ho hd hrun (hw hrun)

end IGBlueprint.Lib.N42_1ExecuteExact


