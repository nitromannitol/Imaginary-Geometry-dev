import IGBlueprint.Lib.N42_1FieldUpdate
import IGBlueprint.Lib.N42_1EventRead
import IGBlueprint.Lib.N42_1RecordAgreement

/-! A Borel finite outward iteration. Its state carries the entire
record and the same actual unshifted field for the next launch. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Iteration

open N42_1OutwardCode N42_1RecordUpdate N42_1EventRead N42_1RecordOperations N42_1RecordAgreement
open N42_1ChartRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- Initial record is deterministic, including the initial closed chart. -/
def initialRecord (k : ℝ) (b : Steps) : RecordCode :=
  (encodeLog [],0,0,Curve.const (realPt 0),encodeWord (b.word k 0 0),false,translateCode 0)

def initial (k : ℝ) (b : Steps) (h : HField) : State := (initialRecord k b,h)

theorem measurable_initial (k : ℝ) (b : Steps) : Measurable (initial k b) :=
  measurable_const.prodMk measurable_id

theorem initial_matches (k : ℝ) (b : Steps) (h : HField) : Matches (initialRecord k b) (Outward.initial k b h) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun z=>?_⟩
  rfl

/-- The literal stopping condition is determined by the disclosed code. -/
def ended (u : BoundaryPlan) (r : RecordCode) : Prop := r.2.2.2.2.2.1=true ∨ u.length≤r.2.1

theorem measurableSet_ended (u : BoundaryPlan) : MeasurableSet {r | ended u r} :=
  (measurable_snd.snd.snd.snd.snd.fst (measurableSet_singleton true)).union
    (measurableSet_le measurable_const measurable_snd.fst)

theorem ended_iff {u : BoundaryPlan} {r : RecordCode} {c : Outward} (hr : Matches r c) :
    ended u r ↔ c.ended u := by
  unfold ended Outward.ended
  rw [hr.2.1,hr.2.2.2.2.2.1]

/-- Apply one observed instruction to the prior code and field. -/
def execute (k : ℝ) (i : BoundaryTurn) (p : State) : State :=
  let e := event k i p
  (update k (p.1,e),N42_1FieldUpdate.field k ((p.1,e),p.2))

theorem measurable_execute (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (execute k i) := by
  have h := measurable_fst.prodMk (measurable_event k i hi)
  exact ((measurable_update k).comp h).prodMk ((N42_1FieldUpdate.measurable_field k).comp (h.prodMk measurable_snd))

/-- The instruction indexed by a disclosed finite count is Borel. -/
def atIndex (k : ℝ) (u : BoundaryPlan) (p : State) (n : ℕ) : State :=
  match u[n]? with
  | none => p
  | some i => execute k i p

theorem measurable_atIndex (k : ℝ) (u : BoundaryPlan) (hu : u.valid) :
    Measurable fun p : State × ℕ => atIndex k u p.1 p.2 := by
  apply measurable_from_prod_countable_left
  intro n
  change Measurable (fun x : State => match u[n]? with
    | none => x
    | some i => execute k i x)
  cases h : u[n]? with
  | none => exact measurable_id
  | some i => exact measurable_execute k i (hu.2.1 i (List.mem_of_getElem? h))

/-- After the last instruction or infinite completion the record stays fixed. -/
def step (k : ℝ) (u : BoundaryPlan) (p : State) : State :=
  if ended u p.1 then p else atIndex k u p p.1.2.1

theorem measurable_step (k : ℝ) (u : BoundaryPlan) (hu : u.valid) : Measurable (step k u) :=
  Measurable.ite (measurable_fst (measurableSet_ended u)) measurable_id
    ((measurable_atIndex k u hu).comp (measurable_id.prodMk measurable_fst.snd.fst))

def atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) (n : ℕ) : State :=
  (step k u)^[n] (initial k b h)

theorem measurable_atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (hu : u.valid) (n : ℕ) :
    Measurable fun h => atStage k b u h n :=
  ((measurable_step k u hu).iterate n).comp (measurable_initial k b)

end IGBlueprint.Lib.N42_1Iteration

#print axioms IGBlueprint.Lib.N42_1Iteration.measurable_atStage
#print axioms IGBlueprint.Lib.N42_1Iteration.initial_matches
