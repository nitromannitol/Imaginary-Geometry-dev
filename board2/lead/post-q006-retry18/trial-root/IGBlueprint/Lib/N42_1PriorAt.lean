import IGBlueprint.Lib.N42_1RecordReplay
import IGBlueprint.Lib.N42_1Iteration
import IGBlueprint.Lib.N42_1CutLawOfCode

/-! The new record at a known iteration number determines the old
record. Already-ended states stay put. Otherwise the full history has
exactly the iteration length and the next event is appended. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1PriorAt
open N42_1OutwardCode N42_1RecordReplay N42_1Iteration N42_1RecordUpdate
open N42_1EventRead (State)

def logLength (r : RecordCode) : ℕ := (N42_1ListCode.decode r.1).length

theorem measurable_logLength : Measurable logLength :=
  N42_1ListCode.measurable_length.comp (N42_1ListCode.measurable_decode.comp measurable_fst)

def priorAt (k : ℝ) (b : Steps) (n : ℕ) (r : RecordCode) : RecordCode :=
  if n<logLength r then (priorAndEvent k b r).1 else r

theorem measurable_priorAt (k : ℝ) (b : Steps) (n : ℕ) : Measurable (priorAt k b n) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_logLength)
    (measurable_priorAndEvent k b).fst measurable_id

theorem step_length {k : ℝ} {u : BoundaryPlan} {p : State} (he : ¬ended u p.1) :
    logLength (step k u p).1=logLength p.1+1 := by
  have h : p.1.2.1<u.length := lt_of_not_ge fun h=>he (Or.inr h)
  have hi : u[p.1.2.1]?=some u[p.1.2.1] := List.getElem?_eq_getElem h
  unfold step
  rw [if_neg he]
  unfold atIndex
  rw [hi]
  change (N42_1ListCode.decode (append (p.1,N42_1EventRead.event k u[p.1.2.1] p))).length=logLength p.1+1
  rw [decode_append,List.length_append]
  rfl

/-- Before ending, exactly one record is created at every step. -/
theorem length_atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (g : HField) (n : ℕ) :
    logLength (atStage k b u g n).1≤n ∧
    (¬ended u (atStage k b u g n).1→logLength (atStage k b u g n).1=n) := by
  induction n with
  | zero =>
    change (N42_1ListCode.decode (encodeLog [])).length≤0 ∧ _
    simp [atStage,initial,initialRecord,logLength,encodeLog,N42_1ListCode.decode_code]
  | succ n ih =>
    let p := atStage k b u g n
    have he : atStage k b u g (n+1)=step k u p := by
      change (step k u)^[n+1] (initial k b g)=step k u ((step k u)^[n] (initial k b g))
      rw [Function.iterate_succ_apply']
    rw [he]
    by_cases he : ended u p.1
    · rw [step,if_pos he]
      exact ⟨ih.1.trans (Nat.le_succ n),fun h=>False.elim (h he)⟩
    · rw [step_length he,ih.2 he]
      exact ⟨le_rfl,fun _=>rfl⟩

/-- Exact Borel recovery of the preceding record from the next one at
the same known iteration, including already-ended branches. -/
theorem priorAt_step {k : ℝ} {b : Steps} {u : BoundaryPlan} {p : State} {n : ℕ}
    (hr : p.1=replayList k b (N42_1ListCode.decode p.1.1))
    (hLen : logLength p.1≤n) (hFull : ¬ended u p.1→logLength p.1=n) :
    priorAt k b n (step k u p).1=p.1 := by
  by_cases he : ended u p.1
  · rw [step,if_pos he,priorAt,if_neg (not_lt_of_ge hLen)]
  · have hNew : n<logLength (step k u p).1 := by rw [step_length he,hFull he];omega
    rw [priorAt,if_pos hNew]
    have h : p.1.2.1<u.length := lt_of_not_ge fun h=>he (Or.inr h)
    have hi : u[p.1.2.1]?=some u[p.1.2.1] := List.getElem?_eq_getElem h
    unfold step
    rw [if_neg he]
    unfold atIndex
    rw [hi]
    change (priorAndEvent k b (update k (p.1,N42_1EventRead.event k u[p.1.2.1] p))).1=p.1
    rw [priorAndEvent_update hr]

theorem priorAt_atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (g : HField) (n : ℕ) :
    priorAt k b n (atStage k b u g (n+1)).1=(atStage k b u g n).1 := by
  let p := atStage k b u g n
  have he : atStage k b u g (n+1)=step k u p := by
    change (step k u)^[n+1] (initial k b g)=step k u ((step k u)^[n] (initial k b g))
    rw [Function.iterate_succ_apply']
  rw [he]
  exact priorAt_step (N42_1RecordReplay.atStage_replay k b u g n)
    (length_atStage k b u g n).1 (length_atStage k b u g n).2

end IGBlueprint.Lib.N42_1PriorAt

#print axioms IGBlueprint.Lib.N42_1PriorAt.length_atStage
#print axioms IGBlueprint.Lib.N42_1PriorAt.priorAt_atStage
