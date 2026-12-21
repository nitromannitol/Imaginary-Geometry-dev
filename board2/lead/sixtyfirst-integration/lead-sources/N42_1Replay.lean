import IGBlueprint.Lib.N42_1Iteration
import IGBlueprint.Lib.N42_1ListCode

/-! The active field is a function of the initial field and the
disclosed finite history. Replaying its events makes this dependence
jointly Borel, before imposing any geometric admissibility. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1Replay

open N42_1OutwardCode N42_1RecordUpdate N42_1Iteration N42_1EventRead

/-- The active field update only needs the new event code. -/
def eventField (k : ℝ) (b : Steps) (p : EventCode × HField) : HField :=
  N42_1FieldUpdate.field k ((initialRecord k b,p.1),p.2)

theorem measurable_eventField (k : ℝ) (b : Steps) : Measurable (eventField k b) :=
  (N42_1FieldUpdate.measurable_field k).comp ((
    measurable_const.prodMk (measurable_fst : Measurable (Prod.fst : EventCode × HField → EventCode))).prodMk measurable_snd)

theorem eventField_eq (k : ℝ) (b : Steps) (r : RecordCode) (e : EventCode) (h : HField) :
    eventField k b (e,h)=N42_1FieldUpdate.field k ((r,e),h) := rfl

def replayN (k : ℝ) (b : Steps) : ℕ → List EventCode × HField → HField
  | 0,p => p.2
  | n+1,p => eventField k b (p.1.getD n (encodeEvent defaultEvent),replayN k b n p)

theorem measurable_replayN (k : ℝ) (b : Steps) (n : ℕ) : Measurable (replayN k b n) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    exact (measurable_eventField k b).comp
      (((N42_1ListCode.measurable_getD (encodeEvent defaultEvent) n).comp measurable_fst).prodMk ih)

theorem replayN_eq_take (k : ℝ) (b : Steps) (l : List EventCode) (g : HField)
    (n : ℕ) (hn : n≤l.length) :
    replayN k b n (l,g) = (l.take n).foldl (fun h e => eventField k b (e,h)) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n<l.length := hn
    rw [replayN,ih hlt.le,List.take_add_one,List.foldl_append]
    simp [List.getD_eq_getElem?_getD,hlt]

/-- The complete finite replay, from the disclosed padded code. -/
def replay (k : ℝ) (b : Steps) (p : LogCode × HField) : HField :=
  (N42_1ListCode.decode p.1).foldl (fun h e => eventField k b (e,h)) p.2

theorem measurable_replay (k : ℝ) (b : Steps) : Measurable (replay k b) := by
  have hN : Measurable fun p : (List EventCode × HField) × ℕ =>
      replayN k b p.2 p.1 := measurable_from_prod_countable_left (measurable_replayN k b)
  have hL : Measurable fun p : LogCode × HField => N42_1ListCode.decode p.1 :=
    N42_1ListCode.measurable_decode.comp measurable_fst
  have he : replay k b = fun p => replayN k b (N42_1ListCode.decode p.1).length
      (N42_1ListCode.decode p.1,p.2) := by
    funext p
    rw [replayN_eq_take k b _ _ _ le_rfl,List.take_length]
    rfl
  rw [he]
  exact hN.comp ((hL.prodMk measurable_snd).prodMk (N42_1ListCode.measurable_length.comp hL))

theorem replay_append (k : ℝ) (b : Steps) (r : RecordCode) (e : EventCode) (g : HField) :
    replay k b (append (r,e),g) = eventField k b (e,replay k b (r.1,g)) := by
  unfold replay
  rw [decode_append,List.foldl_append]
  rfl

/-- The same active field appears in the coded state and the replay of
its record after one finite-program transition. -/
theorem step_replay {k : ℝ} {b : Steps} {u : BoundaryPlan} {g : HField} {p : State}
    (hp : p.2=replay k b (p.1.1,g)) :
    (step k u p).2=replay k b ((step k u p).1.1,g) := by
  unfold step
  split_ifs with he
  · exact hp
  · unfold atIndex
    split
    · exact hp
    · rename_i i hi
      unfold execute
      dsimp only
      rw [←eventField_eq k b p.1 (event k i p) p.2,hp]
      exact (replay_append k b p.1 (event k i p) g).symm

/-- Every finite state has the original field replayed through its
own disclosed history. -/
theorem atStage_replay (k : ℝ) (b : Steps) (u : BoundaryPlan) (g : HField) (n : ℕ) :
    (atStage k b u g n).2=replay k b ((atStage k b u g n).1.1,g) := by
  induction n with
  | zero =>
    change g=replay k b (encodeLog [],g)
    simp [replay,encodeLog,N42_1ListCode.decode_code]
  | succ n ih =>
    unfold atStage at *
    rw [Function.iterate_succ_apply']
    exact step_replay ih

end IGBlueprint.Lib.N42_1Replay

#print axioms IGBlueprint.Lib.N42_1Replay.measurable_replay
#print axioms IGBlueprint.Lib.N42_1Replay.atStage_replay
