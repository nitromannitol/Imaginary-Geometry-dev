import IGBlueprint.Outward
import IGBlueprint.Lib.N42_1ListCode
import IGBlueprint.Lib.N42_1StageCode
import IGBlueprint.Lib.N42_1ChartRead

/-! A countable Borel observation of the outward history. Every retained
stage includes its complete actual closed trace and force labels. The
chart is coded only on the closed half-plane which is disclosed by info. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1OutwardCode

open N42_1ChartRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev WordCode := (ℕ × (ℕ → ℝ × ℝ)) × (ℕ × (ℕ → ℝ × ℝ))

def encodeWord (w : Word) : WordCode := (N42_1ListCode.code (0,0) w.left,N42_1ListCode.code (0,0) w.right)

def decodeWord (w : WordCode) : Word := ⟨N42_1ListCode.decode w.1,N42_1ListCode.decode w.2⟩

theorem measurable_encodeWord : Measurable encodeWord := by
  have h : Measurable fun w : Word => (w.left,w.right) := comap_measurable _
  exact ((N42_1ListCode.measurable_code (0,0)).comp h.fst).prodMk
    ((N42_1ListCode.measurable_code (0,0)).comp h.snd)

theorem measurable_decodeWord : Measurable decodeWord :=
  StageLaw.measurable_of_comap ((N42_1ListCode.measurable_decode).comp measurable_fst |>.prodMk
    (N42_1ListCode.measurable_decode.comp measurable_snd))

theorem decode_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  cases w
  simp [encodeWord,decodeWord,N42_1ListCode.decode_code]

/-- Both the presence bit and the full stage code are retained, with a
small finite direction code for a connector. -/
abbrev EventCode := ℝ × (Bool × N42_1StageCode.Code) × ℕ × ℝ≥0∞ × Bool × Bool

def directionCode : Option Side → ℕ
  | none => 0
  | some .left => 1
  | some .right => 2

def directionRead (n : ℕ) : Option Side := if n=1 then some .left else if n=2 then some .right else none

theorem measurable_directionCode : Measurable directionCode := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have h : directionCode ⁻¹' {0} = {none} := by ext o; cases o with | none => simp [directionCode] | some s => cases s <;> simp [directionCode]
    rw [h]
    exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  | succ n =>
    have h : directionCode ⁻¹' {n+1} = some '' {s : Side | directionCode (some s)=n+1} := by
      ext o
      cases o <;> simp [directionCode]
    rw [h]
    exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_,by simp, rfl⟩)

theorem measurable_directionRead : Measurable directionRead := measurable_from_nat

theorem measurable_isSome {T : Type} [MeasurableSpace T] : Measurable (Option.isSome : Option T → Bool) := by
  refine measurable_to_countable' fun b => ?_
  cases b with
  | false =>
    have h : Option.isSome ⁻¹' {false} = ({none} : Set (Option T)) := by ext o; cases o <;> simp
    rw [h]
    exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  | true =>
    have h : Option.isSome ⁻¹' {true} = ({none} : Set (Option T))ᶜ := by ext o; cases o <;> simp
    rw [h]
    exact (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)).compl

def encodeEvent (e : WordEvent) : EventCode :=
  (e.θ,(e.active.isSome,N42_1StageCode.encode (e.active.getD default)),directionCode e.direction,
    e.duration,e.naturalEnd,e.used)

def decodeEvent (p : EventCode) : WordEvent :=
  ⟨p.1,if p.2.1.1 then some (N42_1StageCode.decode p.2.1.2) else none,
    directionRead p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩

theorem measurable_encodeEvent : Measurable encodeEvent := by
  have h : Measurable fun e : WordEvent => (e.θ,e.active,e.direction,e.duration,e.naturalEnd,e.used) :=
    comap_measurable _
  exact h.fst.prodMk ((((measurable_isSome).comp h.snd.fst).prodMk
    (N42_1StageCode.measurable_encode.comp ((N21_1Pair.measurable_option_getD default).comp h.snd.fst))).prodMk
    ((measurable_directionCode.comp h.snd.snd.fst).prodMk h.snd.snd.snd))

theorem measurable_decodeEvent : Measurable decodeEvent := by
  apply StageLaw.measurable_of_comap
  refine measurable_fst.prodMk ?_
  refine (Measurable.ite (measurable_snd.fst.fst (measurableSet_singleton true))
    (N21_3.measurable_some_comp (N42_1StageCode.measurable_decode.comp measurable_snd.fst.snd)) measurable_const).prodMk ?_
  exact (measurable_directionRead.comp measurable_snd.snd.fst).prodMk measurable_snd.snd.snd

/-- Every stage in an actual history has continuous coordinates. -/
def continuousEvent (e : WordEvent) : Prop :=
  ∀ a ∈ e.active, Continuous a.W ∧ (∀ s i, Continuous (a.V s i)) ∧ Continuous a.η

theorem decode_encodeEvent (e : WordEvent) (he : continuousEvent e) : decodeEvent (encodeEvent e) = e := by
  obtain ⟨θ,a,s,t,n,u⟩ := e
  cases a with
  | none => cases s with | none => rfl | some s => cases s <;> simp [decodeEvent,encodeEvent,directionCode,directionRead]
  | some a =>
    obtain ⟨hW,hV,hη⟩ := he a (by simp)
    have hh := N42_1StageCode.decode_encode hW hV hη
    cases s with
    | none => simp [decodeEvent,encodeEvent,directionCode,directionRead,hh]
    | some s => cases s <;> simp [decodeEvent,encodeEvent,directionCode,directionRead,hh]

abbrev LogCode := ℕ × (ℕ → EventCode)

def defaultEvent : WordEvent := ⟨0,none,none,0,false,false⟩

def encodeLog (r : WordLog) : LogCode := N42_1ListCode.code (encodeEvent defaultEvent) (r.map encodeEvent)

def decodeLog (r : LogCode) : WordLog := (N42_1ListCode.decode r).map decodeEvent

theorem measurable_encodeLog : Measurable encodeLog :=
  (N42_1ListCode.measurable_code _).comp (N42_1ListCode.measurable_map_list measurable_encodeEvent)

theorem measurable_decodeLog : Measurable decodeLog :=
  (N42_1ListCode.measurable_map_list measurable_decodeEvent).comp N42_1ListCode.measurable_decode

theorem decode_encodeLog (r : WordLog) (hr : ∀ e ∈ r, continuousEvent e) : decodeLog (encodeLog r) = r := by
  unfold decodeLog encodeLog
  rw [N42_1ListCode.decode_code,List.map_map]
  induction r with
  | nil => rfl
  | cons e r ih =>
    simp only [List.map_cons,Function.comp_apply,decode_encodeEvent e (hr e (by simp))]
    rw [ih (fun d hd => hr d (by simp [hd]))]

/-- The standard Borel record retained at one outward step. -/
abbrev RecordCode := LogCode × ℕ × ℝ × Curve × WordCode × Bool × C(K,Sph)

theorem standardBorelSpace_record : StandardBorelSpace RecordCode := by
  letI := N42_1StageCode.standardBorelSpace_code
  letI : StandardBorelSpace EventCode := inferInstance
  letI : StandardBorelSpace LogCode := @StandardBorelSpace.prod _ _ _ _ inferInstance StandardBorelSpace.pi_countable
  letI : StandardBorelSpace WordCode := StandardBorelSpace.prod
  letI : StandardBorelSpace C(K,Sph) := inferInstance
  infer_instance

/-- Convert the continuous chart code to the literal masked chart read. -/
def decodeInfo (r : RecordCode) : WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap) :=
  (decodeLog r.1,r.2.1,r.2.2.1,r.2.2.2.1,decodeWord r.2.2.2.2.1,r.2.2.2.2.2.1,
    eval r.2.2.2.2.2.2)

theorem measurable_decodeInfo : Measurable decodeInfo := by
  refine (measurable_decodeLog.comp measurable_fst).prodMk ?_
  refine measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk ?_)
  refine measurable_snd.snd.snd.fst.prodMk ?_
  refine (measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk ?_
  refine measurable_snd.snd.snd.snd.snd.fst.prodMk (measurable_pi_iff.2 fun z=>?_)
  exact measurable_eval.comp (measurable_snd.snd.snd.snd.snd.snd.prodMk measurable_const)

end IGBlueprint.Lib.N42_1OutwardCode

#print axioms IGBlueprint.Lib.N42_1OutwardCode.decode_encodeLog
#print axioms IGBlueprint.Lib.N42_1OutwardCode.measurable_decodeInfo
