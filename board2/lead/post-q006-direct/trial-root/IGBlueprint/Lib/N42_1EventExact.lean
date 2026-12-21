import IGBlueprint.Lib.N42_1EventRead
import IGBlueprint.Lib.N42_1RecordAgreement

/-! The Borel event reads exactly the next event of a literal outward
state on its continuous record, with no change to the test or sampler. -/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
noncomputable section
open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1EventExact

open N42_1EventRead N42_1RecordAgreement N42_1OutwardCode N42_1RecordUpdate

variable {k : ℝ} {i : BoundaryTurn} {p : State} {c : Outward}

theorem turn_eq (hr : Matches p.1 c) : turnWord k i p.1 = c.state.turn k i.θ := by
  unfold turnWord SwitchState.turn previous
  rw [hr.2.2.1,hr.2.2.2.2.1,decode_encodeWord]

theorem log_eq (hr : Matches p.1 c) (hl : ∀ e ∈ c.log, continuousEvent e) :
    decodeLog p.1.1 = c.log := by
  rw [hr.1,decode_encodeLog _ hl]

theorem launch_eq (hr : Matches p.1 c) (hh : p.2=c.state.h)
    (hW : Continuous (c.state.strand k i.θ).W)
    (hV : ∀ s j, Continuous ((c.state.strand k i.θ).V s j))
    (hη : Continuous (c.state.strand k i.θ).η) :
    launch k i p = c.state.strand k i.θ := by
  unfold launch
  rw [turn_eq hr,hh]
  change N42_1StageCode.decode (N42_1StageCode.encode (c.state.strand k i.θ)) = _
  exact N42_1StageCode.decode_encode hW hV hη

/-- Exact flow event, with the same full or stopped stage and both
comparison flags computed from the original test and original life. -/
theorem flowEvent_eq (hr : Matches p.1 c) (hh : p.2=c.state.h)
    (hl : ∀ e ∈ c.log, continuousEvent e)
    (hW : Continuous (c.state.strand k i.θ).W)
    (hV : ∀ s j, Continuous ((c.state.strand k i.θ).V s j))
    (hη : Continuous (c.state.strand k i.θ).η) :
    let a := c.state.strand k i.θ
    let τ := i.test c.log a
    let t := min τ a.life
    let b := if t=⊤ then a else RootData.stopped a t.toNNReal
    flowEvent k i p = encodeEvent ⟨i.θ,some b,none,t,decide (a.life≤τ),decide (τ≤a.life)⟩ := by
  have ha := launch_eq hr hh hW hV hη
  have hz := log_eq hr hl
  dsimp only
  unfold flowEvent retained cap testTime encodeEvent directionCode
  rw [ha,hz]
  rfl

/-- Exact walking event, including the chosen tie direction and the
first vertex length. No regularity of the new field is involved. -/
theorem walkEvent_eq (hr : Matches p.1 c) (hl : ∀ e ∈ c.log, continuousEvent e) :
    let w := c.state.turn k i.θ
    let s := Outward.forward w i.atTie
    let L := Outward.lengthToVertex w s
    let τ := i.walk c.log s
    walkEvent k i p.1 = encodeEvent ⟨i.θ,none,some s,min τ L,decide (L≤τ),decide (τ≤L)⟩ := by
  dsimp only
  unfold walkEvent walkTime length forward
  rw [turn_eq hr,log_eq hr hl]
  cases Outward.forward (c.state.turn k i.θ) i.atTie <;> rfl

/-- The decision between the two events agrees with the literal test
at every live prior state with an ordered turned word. -/
theorem event_flow (hr : Matches p.1 c) (hd : c.state.done=false)
    (ho : (c.state.turn k i.θ).ordered) (h : c.state.runs k i.θ) :
    event k i p = flowEvent k i p := by
  unfold event
  rw [turn_eq hr,ready_eq ho,if_pos h.2]

theorem event_walk (hr : Matches p.1 c) (hd : c.state.done=false)
    (ho : (c.state.turn k i.θ).ordered) (h : ¬c.state.runs k i.θ) :
    event k i p = walkEvent k i p.1 := by
  unfold event
  rw [turn_eq hr,ready_eq ho,if_neg (fun hw=>h ⟨hd,hw⟩)]

end IGBlueprint.Lib.N42_1EventExact

#print axioms IGBlueprint.Lib.N42_1EventExact.turn_eq
#print axioms IGBlueprint.Lib.N42_1EventExact.launch_eq
#print axioms IGBlueprint.Lib.N42_1EventExact.flowEvent_eq
#print axioms IGBlueprint.Lib.N42_1EventExact.walkEvent_eq
#print axioms IGBlueprint.Lib.N42_1EventExact.event_flow
#print axioms IGBlueprint.Lib.N42_1EventExact.event_walk
