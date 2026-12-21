import IGBlueprint.Lib.N42_1Iteration
import IGBlueprint.Lib.N42_1RecordOperations

/-! The earlier Borel record can be recovered from the newly accumulated
record by replaying the original finite list of disclosed events. This
provides the inverse observation for each genuine new instruction. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1RecordReplay

open N42_1OutwardCode N42_1RecordUpdate N42_1Iteration N42_1RecordOperations N42_1ChartRead N42_1EventRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev EL := List EventCode

def replayN (k : ℝ) (b : Steps) : ℕ → EL→RecordCode
  | 0,_ => initialRecord k b
  | n+1,l => update k (replayN k b n l,l.getD n (encodeEvent defaultEvent))

theorem measurable_replayN (k : ℝ) (b : Steps) (n : ℕ) : Measurable (replayN k b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_update k).comp (ih.prodMk (N42_1ListCode.measurable_getD (encodeEvent defaultEvent) n))

theorem replayN_eq (k : ℝ) (b : Steps) (l : EL) {n : ℕ} (hn : n≤l.length) :
    replayN k b n l = (l.take n).foldl (fun r e=>update k (r,e)) (initialRecord k b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n<l.length := hn
    rw [replayN,ih hlt.le,List.take_add_one,List.foldl_append]
    simp [List.getD_eq_getElem?_getD,hlt]

/-- Borel evaluation of the literal finite record fold. -/
def replayList (k : ℝ) (b : Steps) (l : EL) : RecordCode :=
  l.foldl (fun r e=>update k (r,e)) (initialRecord k b)

theorem measurable_replayList (k : ℝ) (b : Steps) : Measurable (replayList k b) := by
  have he : replayList k b = fun l=>replayN k b l.length l := by
    funext l
    rw [replayN_eq k b l le_rfl,List.take_length]
    rfl
  rw [he]
  have hm : Measurable (fun p : EL × ℕ => replayN k b p.2 p.1) :=
    measurable_from_prod_countable_left (fun n => measurable_replayN k b n)
  exact hm.comp
    (measurable_id.prodMk N42_1ListCode.measurable_length)

/-- Every actual coded finite state is exactly the replay of its log. -/
theorem step_replay {k : ℝ} {b : Steps} {u : BoundaryPlan} {p : State}
    (hp : p.1=replayList k b (N42_1ListCode.decode p.1.1)) :
    (step k u p).1=replayList k b (N42_1ListCode.decode (step k u p).1.1) := by
  unfold step
  split_ifs
  · exact hp
  · unfold atIndex
    split
    · exact hp
    · rename_i i hi
      unfold execute
      dsimp only
      change update k (p.1,event k i p)=replayList k b (N42_1ListCode.decode (append (p.1,event k i p)))
      rw [decode_append,replayList,List.foldl_append,←replayList,←hp]
      rfl

theorem atStage_replay (k : ℝ) (b : Steps) (u : BoundaryPlan) (g : HField) (n : ℕ) :
    (atStage k b u g n).1=replayList k b (N42_1ListCode.decode (atStage k b u g n).1.1) := by
  induction n with
  | zero =>
    change initialRecord k b=replayList k b (N42_1ListCode.decode (encodeLog []))
    simp [replayList,encodeLog,N42_1ListCode.decode_code]
  | succ n ih =>
    unfold atStage at *
    rw [Function.iterate_succ_apply']
    exact step_replay ih

/-- Reading the last event and the entire preceding finite record is
Borel, including a total default on empty logs. -/
theorem measurable_dropLast : Measurable (List.dropLast : EL→EL) := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i=>?_
  simp only [Function.comp_apply,List.getElem?_dropLast]
  have hlen : Measurable (fun l : EL=>l.length-1) :=
    (measurable_from_nat : Measurable fun n : ℕ=>n-1).comp N42_1ListCode.measurable_length
  exact Measurable.ite (measurableSet_lt measurable_const hlen) (N42_1ListCode.measurable_get i) measurable_const

def lastEvent (l : EL) : EventCode := l.getLast?.getD (encodeEvent defaultEvent)

theorem measurable_lastEvent : Measurable lastEvent := by
  have hlen : Measurable (fun l : EL=>l.length-1) :=
    (measurable_from_nat : Measurable fun n : ℕ=>n-1).comp N42_1ListCode.measurable_length
  have he : lastEvent=fun l=>l.getD (l.length-1) (encodeEvent defaultEvent) := by
    funext l
    rw [lastEvent,List.getLast?_eq_getElem?,List.getD_eq_getElem?_getD]
  rw [he]
  have hm : Measurable (fun p : EL × ℕ => p.1.getD p.2 (encodeEvent defaultEvent)) :=
    measurable_from_prod_countable_left (fun n => N42_1ListCode.measurable_getD (encodeEvent defaultEvent) n)
  exact hm.comp
    (measurable_id.prodMk hlen)

def priorAndEvent (k : ℝ) (b : Steps) (r : RecordCode) : Input :=
  let l := N42_1ListCode.decode r.1
  (replayList k b l.dropLast,lastEvent l)

theorem measurable_priorAndEvent (k : ℝ) (b : Steps) : Measurable (priorAndEvent k b) :=
  ((measurable_replayList k b).comp (measurable_dropLast.comp (N42_1ListCode.measurable_decode.comp measurable_fst))).prodMk
    (measurable_lastEvent.comp (N42_1ListCode.measurable_decode.comp measurable_fst))

/-- The inverse observation recovers both the whole prior record and
the exact new event from a genuine appended record. -/
theorem priorAndEvent_update {k : ℝ} {b : Steps} {r : RecordCode} {e : EventCode}
    (hr : r=replayList k b (N42_1ListCode.decode r.1)) :
    priorAndEvent k b (update k (r,e))=(r,e) := by
  unfold priorAndEvent
  change (replayList k b (N42_1ListCode.decode (append (r,e))).dropLast,
    lastEvent (N42_1ListCode.decode (append (r,e))))=(r,e)
  rw [decode_append,List.dropLast_concat,←hr]
  simp [lastEvent]

end IGBlueprint.Lib.N42_1RecordReplay

#print axioms IGBlueprint.Lib.N42_1RecordReplay.measurable_replayList
#print axioms IGBlueprint.Lib.N42_1RecordReplay.atStage_replay
#print axioms IGBlueprint.Lib.N42_1RecordReplay.priorAndEvent_update
