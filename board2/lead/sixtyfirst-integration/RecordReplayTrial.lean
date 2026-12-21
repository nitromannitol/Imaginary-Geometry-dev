import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Outward
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N4_6HistoryInverse
import InteractingSLE.Spec.Exist.StagedLawStmt
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N4_6Zip
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Foundations.Loewner.TraceClose
import IGBlueprint.Restart
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71
import InteractingSLE.Spec.Supplement.GW2GmBack
import InteractingSLE.Spec.Supplement.GW2ScheduleCanon
import InteractingSLE.Spec.Supplement.StagedRegularize
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N7_1Heights
import InteractingSLE.Spec.Exist.StagedLaw3Word
import InteractingSLE.Spec.Restart.FlowCodeWord
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Boundary
import InteractingSLE.Spec.Exist.FlowField
import IGBlueprint.Lib.N37_3Kill
import IGBlueprint.Lib.N4_6Unzip
import InteractingSLE.Spec.Exist.StagedLawStep
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N37_3KillM

/-! Finite lists described by their length and a padded countable array.
The code and decoding preserve every coordinate, including repeated labels. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1ListCode

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

/-- The observation on lists is the padded optional coordinate array. -/
theorem measurable_get (i : ℕ) : Measurable (fun l : List A => l[i]?) :=
  (measurable_pi_apply i).comp (comap_measurable fun l : List A => fun n : ℕ => l[n]?)

theorem measurable_length : Measurable (List.length : List A → ℕ) := by
  have hle (n : ℕ) : MeasurableSet {l : List A | l.length ≤ n} := by
    have he : {l : List A | l.length ≤ n} = (fun l : List A => l[n]?) ⁻¹' {none} := by
      ext l
      simp [List.getElem?_eq_none_iff]
    rw [he]
    exact measurable_get n (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have he : (fun l : List A => l.length) ⁻¹' {0} = {l | l.length ≤ 0} := by ext l; simp
    rw [he]
    exact hle 0
  | succ n =>
    have he : (fun l : List A => l.length) ⁻¹' {n+1} = {l | l.length ≤ n+1} \ {l | l.length ≤ n} := by
      ext l
      simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_setOf_eq]
      omega
    rw [he]
    exact (hle _).diff (hle _)

/-- Defaulted coordinates of any measurable finite labelled list. -/
theorem measurable_getD (d : A) (i : ℕ) : Measurable fun l : List A => l.getD i d := by
  simpa [List.getD_eq_getElem?_getD,Function.comp_def] using (N21_1Pair.measurable_option_getD d).comp (measurable_get i)

/-- Finite list constructors at a fixed length are Borel. -/
theorem measurable_ofFn {n : ℕ} : Measurable (List.ofFn : (Fin n → A) → List A) := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun f : Fin n → A => (List.ofFn f)[i]?)
  by_cases hi : i < n
  · have he : (fun f : Fin n → A => (List.ofFn f)[i]?) = fun f => some (f ⟨i,hi⟩) := by
      funext f
      simp [hi]
    rw [he]
    exact N21_3.measurable_some_comp (measurable_pi_apply _)
  · have he : (fun f : Fin n → A => (List.ofFn f)[i]?) = fun _ => none := by
      funext f
      simp [hi]
    rw [he]
    exact measurable_const

/-- Variable-length list construction in a standard countable code. -/
def decode (p : ℕ × (ℕ → A)) : List A := List.ofFn fun i : Fin p.1 => p.2 i

theorem measurable_decode : Measurable (decode : ℕ × (ℕ → A) → List A) := by
  have h : Measurable fun p : (ℕ → A) × ℕ => List.ofFn fun i : Fin p.2 => p.1 i := by
    refine measurable_from_prod_countable_left fun n => ?_
    exact measurable_ofFn.comp (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply i.val)
  exact h.comp measurable_swap

/-- Encoding followed by decoding reads the exact list. -/
def code (d : A) (l : List A) : ℕ × (ℕ → A) := (l.length,fun i => l.getD i d)

theorem measurable_code (d : A) : Measurable (code d) :=
  measurable_length.prodMk (measurable_pi_iff.2 fun i => measurable_getD d i)

theorem decode_code (d : A) (l : List A) : decode (code d l) = l := by
  unfold decode code
  convert List.ofFn_get l using 2
  funext i
  simp [List.getD_eq_getElem?_getD]

/-- Transport the codes along a measurable map of individual labels. -/
theorem measurable_map_list {f : A → B} (hf : Measurable f) : Measurable (List.map f) := by
  classical
  apply measurable_comap_iff.2
  apply measurable_pi_iff.2
  intro i
  have hm : Measurable fun o : Option A => o.map f := by
    refine measurable_generateFrom fun S hS => ?_
    rcases hS with rfl | ⟨T,hT,rfl⟩
    · have he : (fun o : Option A => o.map f) ⁻¹' {none} = {none} := by ext o; cases o <;> simp
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    · have he : (fun o : Option A => o.map f) ⁻¹' (some '' T) = some '' (f ⁻¹' T) := by
        ext o
        cases o <;> simp
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_,hf hT,rfl⟩)
  change Measurable (fun l : List A => (l.map f)[i]?)
  simp only [List.getElem?_map]
  change Measurable ((fun o : Option A => o.map f) ∘ fun l : List A => l[i]?)
  exact hm.comp (measurable_get i)

end IGBlueprint.Lib.N42_1ListCode

#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_decode
#print axioms IGBlueprint.Lib.N42_1ListCode.decode_code
#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_map_list

/-! The closed stopped stage has a countable Borel code including the
actual trace. This also covers zero-length stopped stages whose record
keeps the original force labels. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1StageCode

open N2_3 InteractingSLE.Sec2.Assembly

/-- Driver, both families of forces, closed lifetime, and real and
imaginary trace coordinates. -/
abbrev Code := StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode

theorem standardBorelSpace_code : StandardBorelSpace Code := by
  letI := standardBorelSpace_stageCode
  letI : StandardBorelSpace InteractingSLE.Sec2.Assembly.PCode := StandardBorelSpace.pi_countable
  infer_instance

def encode (a : Stage) : Code := (code a,enc (Complex.re ∘ a.η),enc (Complex.im ∘ a.η))

theorem measurable_encode : Measurable encode :=
  measurable_code.prodMk ((measurable_enc_comp fun t => Complex.continuous_re.measurable.comp
    (PathMeasurable.measurable_eta_at t)).prodMk (measurable_enc_comp fun t =>
      Complex.continuous_im.measurable.comp (PathMeasurable.measurable_eta_at t)))

/-- A total decoder, continuous on every code in all the time coordinates. -/
def decode (c : Code) : Stage := ⟨decodeDrive c.1,fun t => (regC c.2.1 t:ℂ)+(regC c.2.2 t:ℂ)*Complex.I⟩

theorem continuous_decode (c : Code) : Continuous (decode c).W ∧
    (∀ s i, Continuous ((decode c).V s i)) ∧ Continuous (decode c).η := by
  refine ⟨continuous_regC _,fun s i => continuous_regC _,?_⟩
  exact (Complex.continuous_ofReal.comp (continuous_regC _)).add
    ((Complex.continuous_ofReal.comp (continuous_regC _)).mul continuous_const)

theorem measurable_decode : Measurable decode := by
  have hm : Measurable fun c : Code => (decode c).η := by
    refine measurable_pi_iff.2 fun t => ?_
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_pi_apply t).comp (measurable_regC.comp measurable_snd.fst))).add
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply t).comp (measurable_regC.comp measurable_snd.snd))).mul_const _)
  have he : (fun c : Code => decide (Continuous (decode c).η)) = fun _ => true := by
    funext c
    exact decide_eq_true (continuous_decode c).2.2
  have hfl : Measurable fun c : Code => decide (Continuous (decode c).η) := by rw [he]; exact measurable_const
  apply StageLaw.measurable_of_comap
  exact (measurable_decodeDrive.comp measurable_fst).prodMk (hm.prodMk hfl)

/-- The code retains the actual complete stage on every continuous
sample, with no need for a positive lifetime or generated-path predicate. -/
theorem decode_encode {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hη : Continuous a.η) : decode (encode a) = a := by
  have hD := decodeDrive_code ⟨hW,hV⟩
  have het : (decode (encode a)).η = a.η := by
    funext t
    change (regC (enc (Complex.re ∘ a.η)) t:ℂ)+(regC (enc (Complex.im ∘ a.η)) t:ℂ)*Complex.I = a.η t
    rw [regC_enc (Complex.continuous_re.comp hη),regC_enc (Complex.continuous_im.comp hη)]
    exact Complex.re_add_im _
  exact N2_3.stage_ext hD het

end IGBlueprint.Lib.N42_1StageCode

#print axioms IGBlueprint.Lib.N42_1StageCode.measurable_encode
#print axioms IGBlueprint.Lib.N42_1StageCode.measurable_decode
#print axioms IGBlueprint.Lib.N42_1StageCode.decode_encode

/-! Read the closed zipping chart from the recorded driver by taking limits
from the open half-plane. A record with a continuous closed extension has
exactly that extension as its Borel continuous-map code. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1ChartRead

open InteractingSLE InteractingSLE.Exist.StagedLaw
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

abbrev K := (closure half : Set Sph)

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- A countable interior approach to each point in the closed half-plane
provides a jointly observable chart on all its actual continuous fibers. -/
theorem exists_closed_code {A : Type} [MeasurableSpace A] {g : A → ℂ → ℂ}
    (hm : ∀ z ∈ H, Measurable fun a => g a z) :
    ∃ F : A → C(K,Sph), Measurable F ∧ ∀ a (f : SphereMap),
      ContinuousOn f (closure half) → (∀ z ∈ H, f (pt z) = pt (g a z)) →
      ∀ z : K, F a z = f z := by
  have hseq (z : K) : ∃ u : ℕ → ℂ, (∀ n, u n ∈ H) ∧ Tendsto (fun n => pt (u n)) atTop (𝓝 (z:Sph)) := by
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.1 z.2
    choose u hu he using fun n => hs n
    exact ⟨u,hu,ht.congr fun n => (he n).symm⟩
  choose u hu ht using hseq
  let G (a : A) (z : K) := limUnder atTop fun n => pt (g a (u z n))
  have hG (z : K) : Measurable (fun a => G a z) :=
    (StronglyMeasurable.limUnder fun n => (OnePoint.continuous_coe.measurable.comp (hm _ (hu z n))).stronglyMeasurable).measurable
  obtain ⟨F,hFm,hF⟩ := N4_6ChartCode.exists_continuous_code hG
  refine ⟨F,hFm,?_⟩
  intro a f hf he z
  have hEq (p : K) : G a p = f p := by
    have ht' : Tendsto (fun n => pt (u p n)) atTop (𝓝[closure half] (p:Sph)) :=
      tendsto_inf.2 ⟨ht p,tendsto_principal.2 (Eventually.of_forall fun n => subset_closure ⟨u p n,hu p n,rfl⟩)⟩
    exact ((hf p p.2).tendsto.comp ht').congr (fun n => he _ (hu p n)) |>.limUnder_eq
  have hCont : Continuous (G a) := by
    have h := continuousOn_iff_continuous_restrict.1 hf
    convert h using 1
    funext p
    exact hEq p
  exact (hF a hCont z).trans (hEq z)

/-- The actual inverse Loewner chart depends Borel measurably on the
retained driver samples and the recorded duration. -/
theorem exists_record_code : ∃ F : RecData → C(K,Sph), Measurable F ∧ ∀ r (f : SphereMap),
    ContinuousOn f (closure half) → (∀ z ∈ H, f (pt z) = pt ((recChart r).2.1 z)) →
    ∀ z : K, F r z = f z :=
  exists_closed_code (g := fun r z => (recChart r).2.1 z) fun z hz =>
    (N4_6HistoryInverse.measurable_histInv_interior hz).comp measurable_recHist

/-- For all observations the chart code is a measurable function of the
record. It agrees on every sample with a continuous closed chart. -/
def recordCode : RecData → C(K,Sph) := Classical.choose exists_record_code

theorem measurable_recordCode : Measurable recordCode :=
  (Classical.choose_spec exists_record_code).1

theorem recordCode_eq (r : RecData) (f : SphereMap) (hf : ContinuousOn f (closure half))
    (he : ∀ z ∈ H, f (pt z) = pt ((recChart r).2.1 z)) (z : K) :
    recordCode r z = f z := (Classical.choose_spec exists_record_code).2 r f hf he z

/-- Evaluate a chart at a spherical point, using the pole outside the closed
half-plane so that arbitrary records have a total measurable read. -/
def eval (f : C(K,Sph)) (z : Sph) : Sph := if h : z ∈ closure half then f ⟨z,h⟩ else pole

theorem measurable_eval : Measurable fun p : C(K,Sph) × Sph => eval p.1 p.2 := by
  let D : Set (C(K,Sph) × Sph) := {p | p.2 ∈ closure half}
  have hD : MeasurableSet D := measurable_snd isClosed_closure.measurableSet
  let q : D → C(K,Sph) × K := fun p => (p.1.1,⟨p.1.2,p.2⟩)
  have hq : Measurable q := (measurable_fst.comp measurable_subtype_coe).prodMk
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
  exact Measurable.dite (continuous_eval.measurable.comp hq) measurable_const hD

/-- Composition agrees with ordinary chart composition whenever the inner
map takes values in the closed half-plane. -/
theorem exists_comp_code : ∃ G : C(K,Sph) × C(K,Sph) → C(K,Sph), Measurable G ∧
    ∀ f g : C(K,Sph), (∀ z, g z ∈ closure half) → ∀ z, G (f,g) z = eval f (g z) := by
  let F (p : C(K,Sph) × C(K,Sph)) (z : K) := eval p.1 (p.2 z)
  have hFm (z : K) : Measurable fun p => F p z :=
    measurable_eval.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval z).comp measurable_snd))
  obtain ⟨G,hGm,hG⟩ := N4_6ChartCode.exists_continuous_code hFm
  refine ⟨G,hGm,?_⟩
  intro f g hg z
  have hc : Continuous (F (f,g)) := by
    have he : F (f,g) = fun z => f ⟨g z,hg z⟩ := by
      funext z
      simp [F,eval,hg z]
    rw [he]
    exact f.continuous.comp (g.continuous.subtype_mk _)
  exact hG (f,g) hc z

end IGBlueprint.Lib.N42_1ChartRead

#print axioms IGBlueprint.Lib.N42_1ChartRead.exists_record_code
#print axioms IGBlueprint.Lib.N42_1ChartRead.recordCode_eq
#print axioms IGBlueprint.Lib.N42_1ChartRead.measurable_eval
#print axioms IGBlueprint.Lib.N42_1ChartRead.exists_comp_code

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

/-! The operations on a retained outward record are Borel in the coded
closed chart, path, finite log and real connector. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical NNReal

namespace IGBlueprint.Lib.N42_1RecordOperations

open N42_1ChartRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The directed image of a curve in its closed half-plane chart. -/
def mapCurve (F : C(K,Sph)) (c : Curve) : Curve :=
  Curve.ofRaw (N4_6RandomMap.rawImage F c)

theorem measurable_mapCurve : Measurable fun p : C(K,Sph) × Curve => mapCurve p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp
    (N4_6RandomMap.measurable_rawImage isClosed_closure.isCompact ⟨pole,N1_1.pole_mem_closure_half⟩)

theorem mapCurve_eq {F : C(K,Sph)} {f : SphereMap} (hf : ContinuousOn f (closure half))
    (he : ∀ z : K, F z = f z) {c : Curve} (hc : c.trace ⊆ closure half) :
    mapCurve F c = c.map f :=
  N4_6RandomMap.rawImage_eq isClosed_closure.isCompact hf he hc

/-- Real translation of the closed half-plane is Borel as a chart code. -/
def translateCode (x : ℝ) : C(K,Sph) :=
  ⟨fun z => translate (x:ℂ) z,(N5_2.continuous_translate _).comp continuous_subtype_val⟩

theorem measurable_translateCode : Measurable translateCode := by
  apply ContinuousMap.measurable_iff_eval.2
  intro z
  obtain ⟨z,hz⟩ := z
  induction z using OnePoint.rec with
  | infty => exact measurable_const
  | coe z =>
    change Measurable fun x : ℝ => pt (z+(x:ℂ))
    exact OnePoint.continuous_coe.measurable.comp (Complex.continuous_ofReal.measurable.const_add z)

/-- Composition of continuous codes agrees with the literal chart
composition on the closed half-plane. -/
def compCode : C(K,Sph) × C(K,Sph) → C(K,Sph) := Classical.choose exists_comp_code

theorem measurable_compCode : Measurable compCode := (Classical.choose_spec exists_comp_code).1

theorem compCode_eq {F G : C(K,Sph)} (hg : ∀ z, G z ∈ closure half) (z : K) :
    compCode (F,G) z = F ⟨G z,hg z⟩ := by
  unfold compCode
  rw [(Classical.choose_spec exists_comp_code).2 F G hg z]
  simp [eval,hg z]

theorem translateCode_maps (x : ℝ) (z : K) : translateCode x z ∈ closure half :=
  N5_2L.translate_closure (by simp : ((x:ℂ)).im=0) z.2

/-- The real directed connector, with a Borel read of its endpoint. -/
def rawLine (x : ℝ) : RawCurve :=
  ⟨fun u => realPt ((u:ℝ)*x), (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
    (continuous_subtype_val.mul_const x)⟩

theorem measurable_rawLine : Measurable rawLine := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact (OnePoint.continuous_coe.measurable.comp Complex.continuous_ofReal.measurable).comp
    (measurable_id.const_mul (u:ℝ))

theorem linePiece_eq (x : ℝ) : Curve.ofRaw (rawLine x) = linePiece 0 x := by
  unfold linePiece
  apply (N1_2.ofFun_eq_ofRaw _).symm
  intro u
  change realPt ((u:ℝ)*x) = realPt (0+(u:ℝ)*(x-0))
  simp

/-- Appending a record event is measurable even when the log length
is a variable observation. -/
theorem measurable_snoc {A : Type} [MeasurableSpace A] :
    Measurable fun p : List A × A => p.1 ++ [p.2] := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun p : List A × A => (p.1 ++ [p.2])[i]?)
  have hlen := N42_1ListCode.measurable_length.comp (measurable_fst : Measurable (Prod.fst : List A × A → List A))
  have he : (fun p : List A × A => (p.1 ++ [p.2])[i]?) = fun p =>
      if i < p.1.length then p.1[i]? else if i=p.1.length then some p.2 else none := by
    funext p
    by_cases h : i<p.1.length
    · simp [List.getElem?_append_left,h]
    · have hi : p.1.length ≤ i := le_of_not_gt h
      rw [List.getElem?_append_right hi]
      by_cases h' : i=p.1.length
      · simp [h,h']
      · have hd : 0 < i - p.1.length := Nat.sub_pos_of_lt (lt_of_le_of_ne hi (Ne.symm h'))
        simp [h,h',Nat.ne_of_gt hd]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const hlen)
    ((N42_1ListCode.measurable_get i).comp measurable_fst)
    (Measurable.ite (measurableSet_eq_fun measurable_const hlen)
      (N21_3.measurable_some_comp measurable_snd) measurable_const)

/-- Taking a fixed initial portion of a variable-length log is Borel. -/
theorem measurable_take {A : Type} [MeasurableSpace A] (d : A) (n : ℕ) :
    Measurable fun l : List A => l.take n := by
  let f (l : List A) := (min n l.length,fun i => l.getD i d)
  have hf : Measurable f := (measurable_const.min N42_1ListCode.measurable_length).prodMk
    (measurable_pi_iff.2 fun i => N42_1ListCode.measurable_getD d i)
  have he : (fun l : List A => l.take n) = N42_1ListCode.decode ∘ f := by
    funext l
    unfold f N42_1ListCode.decode
    refine List.ext_getElem (by simp [Nat.min_comm]) fun i hi hj => ?_
    have hil : i < l.length := by rw [List.length_take] at hi; omega
    simp [List.getD_eq_getElem?_getD,List.getElem_take,hil]
  rw [he]
  exact N42_1ListCode.measurable_decode.comp hf

end IGBlueprint.Lib.N42_1RecordOperations

#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_mapCurve
#print axioms IGBlueprint.Lib.N42_1RecordOperations.compCode_eq
#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_snoc
#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_take

/-! The inverse chart at a closed positive horizon, including the natural
lifetime. Its continuous extension reads the actual terminal trace tip. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedChart

open InteractingSLE N6_3Inv
open QuantumZipper (Hbar fwdMapInv)

/-- Boundary limits and the bounded displacement of the inverse map give
continuity of the same spherical chart used at strictly alive times. -/
theorem continuous_uzChart_of_bdry {W : ℝ → ℝ} {t : ℝ}
    (hW : Continuous W) (h0 : W 0 = 0) (ht : 0 ≤ t)
    (hb : InteractingSLE.HasBdryLimits (fwdMapInv W t)) : Continuous (uzChart W t) := by
  let F := extendFrom QuantumZipper.H (fwdMapInv W t)
  have hFc : ContinuousOn F Hbar := hb.continuousOn
  obtain ⟨C,hC⟩ := InteractingSLE.exists_norm_fwdMapInv_sub_le hW h0 ht
  have hbound (z : ℂ) (hz : z ∈ Hbar) : ‖F z-z‖ ≤ C := by
    have hzc : z ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz
    haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
    refine le_of_tendsto (((hb.tendsto hz).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm) ?_
    exact eventually_nhdsWithin_of_forall fun u hu => hC u hu
  refine OnePoint.continuous_map (hFc.comp_continuous continuous_foldI foldI_mem) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have hlow : Tendsto (fun z : ℂ => ‖z‖ - C) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ (-C) tendsto_comap
  refine tendsto_atTop_mono (fun z => ?_) hlow
  show ‖z‖ - C ≤ ‖F (foldI z)‖
  have h1 := hbound (foldI z) (foldI_mem z)
  have h2 := norm_sub_norm_le (foldI z) (F (foldI z))
  rw [norm_sub_rev,norm_foldI] at h2
  linarith

/-- At a finite closed positive horizon the actual stage has the same
selected chart, including the terminal tip and the pole. -/
theorem zipChart_closed {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {t : ℝ≥0} (ht : 0 < t) (hl : (t:ℝ≥0∞) ≤ a.life) :
    ContinuousOn (a.zipChart t) (closure half) ∧
    MapsTo (a.zipChart t) (closure half) (closure half) ∧
    (∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
    a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole ∧
    EqOn (a.zipChart t) (uzChart a.toDrive.realDriver t) (closure half) := by
  let W := a.toDrive.realDriver
  have hc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun s : ℝ => a.η s.toNNReal) (Icc 0 (t:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hl
  have htp : 0 < (t:ℝ) := NNReal.coe_pos.2 ht
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hc hz htp hηc
  have hcontinuous := continuous_uzChart_of_bdry hc hz htp.le hb
  have he : ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ H, f (pt z) = pt (a.unzip t z) :=
    ⟨uzChart W t,hcontinuous.continuousOn,fun z hz' => uzChart_pt hc hz htp.le hz'⟩
  have hh : ContinuousOn (a.zipChart t) (closure half) ∧
      ∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z) := Classical.epsilon_spec he
  have hEq : EqOn (a.zipChart t) (uzChart W t) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hh.1 hcontinuous.continuousOn subset_closure le_rfl
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz',uzChart_pt hc hz htp.le hz']
    rfl
  have hm : MapsTo (a.zipChart t) half half := by
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz']
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H hc hz htp.le hz',rfl⟩
  have hzero : pt (0:ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp)
  refine ⟨hh.1,hm.closure_of_continuousOn hh.1,hh.2,?_,?_,hEq⟩
  · rw [hEq hzero,N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0:ℂ) ∈ Hbar),
      TraceClose.extendFrom_zero_eq hη hc hz htp hηc]
    simp only [Real.toNNReal_coe]
  · rw [hEq N1_1.pole_mem_closure_half]
    rfl

end IGBlueprint.Lib.N42_1ClosedChart

#print axioms IGBlueprint.Lib.N42_1ClosedChart.continuous_uzChart_of_bdry
#print axioms IGBlueprint.Lib.N42_1ClosedChart.zipChart_closed

/-! Zero-time own stops retain the exact initial chart, force word and
field, also when an instruction is followed by another one. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1Origin

/-- The rewording at capacity zero preserves each original labelled mark. -/
theorem reword_zero {a : Stage} {w : Word} (ha : N2_3.Regular w a) : a.reword w 0 = w := by
  obtain ⟨-, -, hW, hL,hR⟩ := ha
  have hl : (a.reword w 0).left = w.left := by
    change List.ofFn (fun i => (a.toDrive.left w i 0-a.W 0,w.ρL i)) = w.left
    simp_rw [hW,hL,sub_zero]
    exact List.ofFn_get w.left
  have hr : (a.reword w 0).right = w.right := by
    change List.ofFn (fun i => (a.toDrive.right w i 0-a.W 0,w.ρR i)) = w.right
    simp_rw [hW,hR,sub_zero]
    exact List.ofFn_get w.right
  cases he : a.reword w 0 with
  | mk l r =>
    cases w with
    | mk wl wr =>
      simp only [he] at hl hr
      cases hl
      cases hr
      rfl

/-- The exact chosen closed chart at zero capacity is the identity. -/
theorem zipChart_zero {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) :
    EqOn (a.zipChart 0) id (closure half) := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hi : EqOn (a.unzip 0) id H := by
    intro z hz
    exact InteractingSLE.fwdMapInv_zero_time hc hzero hz
  have he : ∃ f : SphereMap, ContinuousOn f (closure half) ∧ ∀ z ∈ H, f (pt z) = pt (a.unzip 0 z) :=
    ⟨id,continuous_id.continuousOn,fun z hz => congrArg pt (hi hz).symm⟩
  have h := Classical.epsilon_spec he
  refine EqOn.of_subset_closure (s := half) ?_ h.1 continuous_id.continuousOn subset_closure le_rfl
  rintro _ ⟨z,hz,rfl⟩
  exact (h.2 z hz).trans (congrArg pt (hi hz))

/-- The active field at zero capacity is the unchanged original field. -/
theorem active_zero {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) (k : ℝ) (T : HField) :
    a.active k T 0 = T := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  unfold Stage.active
  have he : pullAdd hWin (a.unzip 0)
      (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver 0 (a.unzip 0 z)).im) T =
      pullAdd hWin id (fun _ => 0) T := by
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz
      exact InteractingSLE.fwdMapInv_zero_time hc hzero hz
    · intro z hz
      simp [InteractingSLE.Coupling.MartMeans2.logDerivFwd_zero]
  change pullAdd hWin (a.unzip 0) (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver 0 (a.unzip 0 z)).im) T = T
  rw [he,N21_2.pullAdd_id_restrict le_rfl,N21_2.restrictField_self]

end IGBlueprint.Lib.N42_1Origin

#print axioms IGBlueprint.Lib.N42_1Origin.reword_zero
#print axioms IGBlueprint.Lib.N42_1Origin.zipChart_zero
#print axioms IGBlueprint.Lib.N42_1Origin.active_zero

/-! A Borel code of the actual finite-stage inverse chart. The reader
uses only the closed driver prefix (on every actual regular sample). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StageChartCode

open InteractingSLE.Exist.StagedLaw InteractingSLE InteractingSLE.Theorem14.StagedReg
open InteractingSLE.Theorem14.GW2TipSystem QuantumZipper
open N42_1ChartRead

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Normalize a driver's representative on every stage code. For a
continuous driver starting at zero this leaves every value intact. -/
def driver (a : Stage) : (ℝ≥0 → ℝ) × ℝ≥0∞ :=
  regularize ⊤ (a.W,⊤)

theorem measurable_driver : Measurable driver :=
  (measurable_regularize ⊤).comp
    ((measurable_pi_iff.2 N4_1Stage.measurable_W_at).prodMk measurable_const)

theorem driver_eq {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) : driver a = (a.W,⊤) := by
  apply Prod.ext
  · funext t
    exact regularize_eq_of_le (t := ⊤) hW0 hW.continuousOn (by simp)
  · exact regularize_snd _ _

/-- A jointly Borel read of the chart at a finite observed time. -/
def chartCode (a : Stage) (t : ℝ≥0) : C(K,Sph) :=
  recordCode (recOf (t:ℝ≥0∞) (driver a))

theorem measurable_chartCode : Measurable fun p : Stage × ℝ≥0 => chartCode p.1 p.2 :=
  measurable_recordCode.comp
    (InteractingSLE.Theorem14.GW2Schedule.measurable_recOf_joint (measurable_driver.comp measurable_fst)
      (fun p => isRegularDriver_regularize ⊤ _) (measurable_coe_nnreal_ennreal.comp measurable_snd))

/-- Every continuous driver with zero initial value has the same actual
inverse Loewner chart at a finite time as its record. The equality
includes the terminal point whenever the chart extends continuously. -/
theorem chartCode_eq {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (t : ℝ≥0)
    (hc : ContinuousOn (a.zipChart t) (closure half))
    (he : ∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) (z : K) :
    chartCode a t z = a.zipChart t z := by
  let R := recOf (t:ℝ≥0∞) (driver a)
  have htime : rtime R = (t:ℝ) := by
    dsimp [R]
    rw [driver_eq hW hW0,rtime_recOf_coe]
    simp
  have hEq : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := by
    intro s hs
    have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h := Gm.rdrv_recOfDriver (q₀ := t) hW hW0 s.toNNReal
    rw [min_eq_left hs',Gm.recOfDriver_eq_recOf] at h
    rw [Real.coe_toNNReal _ hs.1] at h
    simpa [R,driver_eq hW hW0,Drive.realDriver] using h.symm
  have hwc := hW.comp continuous_real_toNNReal
  have hwzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  apply recordCode_eq R (a.zipChart t) hc _ z
  intro x hx
  rw [he x hx,recChart_eq]
  change pt (a.unzip t x) = pt (fwdMapInv (rdrv R) (rtime R) x)
  rw [htime]
  exact congrArg pt (LP.fwdMapInv_eq_of_eqOn_Icc hwc (continuous_rdrv R) hwzero (rdrv_zero R)
    t.coe_nonneg hEq hx)

end IGBlueprint.Lib.N42_1StageChartCode

#print axioms IGBlueprint.Lib.N42_1StageChartCode.measurable_chartCode
#print axioms IGBlueprint.Lib.N42_1StageChartCode.chartCode_eq

/-! Borel versions of the actual finite directed stage prefixes and full
paths. These use the frozen Curve.ofFun and are valid at capacity zero. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory
open scoped NNReal Classical

namespace IGBlueprint.Lib.N42_1StageCurve

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

set_option maxHeartbeats 800000 in
/-- Read the regularized actual trace at a variable observed time. -/
theorem measurable_etaTime : Measurable fun p : Stage × ℝ≥0 => StageLaw.creg p.1.η p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.creg a.η t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_creg PathMeasurable.measurable_eta_at)
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_creg a.η) h).comp
    measurable_swap

/-- The actual stopped path at any finite recorded duration, with a
continuous representative on all samples of the Borel code. -/
def rawSegment (p : Stage × ℝ≥0) : RawCurve :=
  ⟨fun u => pt (StageLaw.creg p.1.η ((p.2:ℝ)*(u:ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((StageLaw.continuous_creg _).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.const_mul _)))⟩

theorem measurable_rawSegment : Measurable rawSegment := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact PathMeasurable.measurable_pt.comp (measurable_etaTime.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp
      ((NNReal.continuous_coe.measurable.comp measurable_snd).mul_const (u:ℝ)))))

def segment (a : Stage) (t : ℝ≥0) : Curve := Curve.ofRaw (rawSegment (a,t))

theorem measurable_segment : Measurable fun p : Stage × ℝ≥0 => segment p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp measurable_rawSegment

theorem segment_eq (a : Stage) (t : ℝ≥0) (hη : Continuous a.η) : segment a t = a.segment t := by
  unfold segment Stage.segment
  congr 1
  ext u
  rw [N1_2.ofFun_spec (f := fun x : ℝ => pt (a.η ((t:ℝ)*x).toNNReal))
    (OnePoint.continuous_coe.comp (hη.comp
      (continuous_real_toNNReal.comp (continuous_id.const_mul (t:ℝ))))).continuousOn u]
  simp [rawSegment,StageLaw.creg_eq hη]

/-- Read the same full directed path including an infinite hold. -/
theorem path_eq (a : Stage) (ha : a.generated) : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
  (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha)).symm

end IGBlueprint.Lib.N42_1StageCurve

#print axioms IGBlueprint.Lib.N42_1StageCurve.measurable_segment
#print axioms IGBlueprint.Lib.N42_1StageCurve.segment_eq

/-! A Borel restarted word at a boundary connector, using the sorted finite
force data and the exact flow-line word at the translated origin. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1RootCode

open InteractingSLE InteractingSLE.Restart InteractingSLE.Exist.Staged
open InteractingSLE.Exist.StagedLaw N2_3KK
open PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

/-- A padded mark reads the original finite list entry when present. -/
def mark (w : Word) (s : Side) (i : ℕ) : ℝ × ℝ := (w.atSide s).getD i (0,0)

theorem measurable_mark (s : Side) (i : ℕ) : Measurable fun w => mark w s i := by
  cases s
  · simpa [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_left_get i)
  · simpa [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_right_get i)

/-- The sorted boundary word including the original zero and repeated sites. -/
def code (k : ℝ) (w : Word) : BoundaryWord :=
  forceWord k w.left.length w.right.length (fun i => (mark w .left i).1)
    (fun i => (mark w .right i).1) (fun i => (mark w .left i).2)
    (fun i => (mark w .right i).2) 0

theorem measurable_code (k : ℝ) : Measurable (code k) :=
  measurable_forceWord k (measurable_length measurable_left_get) (measurable_length measurable_right_get)
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_mark .left i))
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_mark .right i))
    (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_mark .left i))
    (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_mark .right i)) measurable_const

theorem mark_left (w : Word) (i : Fin w.left.length) :
    mark w .left i = (w.xL i,w.ρL i) := by
  simp [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Word.xL,Word.ρL]

theorem mark_right (w : Word) (i : Fin w.right.length) :
    mark w .right i = (w.xR i,w.ρR i) := by
  simp [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Word.xR,Word.ρR]

theorem order {w : Word} (hw : w.ordered) :
    IsMarkOrder w.left.length w.right.length (fun i => (mark w .left i).1)
      (fun i => (mark w .right i).1) := by
  refine ⟨fun i j hij hj => ?_,fun i hi => ?_,fun i j hij hj => ?_,fun i hi => ?_⟩
  · have hi := lt_of_le_of_lt hij hj
    change (mark w .left (⟨j,hj⟩ : Fin w.left.length)).1 ≤ (mark w .left (⟨i,hi⟩ : Fin w.left.length)).1
    rw [mark_left,mark_left]
    exact hw.1 hij
  · exact (congrArg Prod.fst (mark_left w ⟨i,hi⟩)).trans_le (hw.2.1 ⟨i,hi⟩)
  · have hi := lt_of_le_of_lt hij hj
    change (mark w .right (⟨i,hi⟩ : Fin w.right.length)).1 ≤ (mark w .right (⟨j,hj⟩ : Fin w.right.length)).1
    rw [mark_right,mark_right]
    exact hw.2.2.1 hij
  · exact (hw.2.2.2 ⟨i,hi⟩).trans_eq (congrArg Prod.fst (mark_right w ⟨i,hi⟩)).symm

/-- Sorting retains precisely the finite set of original breakpoints. -/
theorem jumps_code {w : Word} (hw : w.ordered) (k : ℝ) : (code k w).jumps = N7_1H.marksF w := by
  classical
  ext x
  rw [BoundaryWord.mem_jumps,← Finset.mem_coe,N7_1H.coe_marksF,N7_1H.mem_marks]
  change (∃ i, i < w.left.length+1+w.right.length ∧
    cumMax (rawPos w.left.length (fun j => (mark w .left j).1) (fun j => (mark w .right j).1)) i = x) ↔ _
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [cumMax_rawPos (order hw) hi,rawPos] at hx
    split_ifs at hx with hL h0
    · have h : w.left.length-1-i < w.left.length := by omega
      exact Or.inr (Or.inl ⟨w.left.get ⟨_,h⟩,List.get_mem _ _,(congrArg Prod.fst (mark_left w ⟨_,h⟩)).symm.trans hx⟩)
    · exact Or.inl hx.symm
    · have h : i-w.left.length-1 < w.right.length := by omega
      exact Or.inr (Or.inr ⟨w.right.get ⟨_,h⟩,List.get_mem _ _,(congrArg Prod.fst (mark_right w ⟨_,h⟩)).symm.trans hx⟩)
  · rintro (rfl | ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩)
    · refine ⟨w.left.length,by omega,?_⟩
      rw [cumMax_rawPos (order hw) (by omega),rawPos]
      simp
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.1 hm
      refine ⟨w.left.length-1-j,by omega,?_⟩
      rw [cumMax_rawPos (order hw) (by omega),rawPos,if_pos (by omega),show w.left.length-1-(w.left.length-1-(j:ℕ)) = j from by omega]
      exact congrArg Prod.fst (mark_left w j)
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.1 hm
      refine ⟨w.left.length+1+j,by omega,?_⟩
      rw [cumMax_rawPos (order hw) (by omega),rawPos,if_neg (by omega),if_neg (by omega),show w.left.length+1+(j:ℕ)-w.left.length-1 = j from by omega]
      exact congrArg Prod.fst (mark_right w j)

/-- Away from breakpoints the code has exactly the original boundary height. -/
theorem fn_code {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ N7_1H.marksF w) :
    (code k w).fn x = w.heights k x := by
  have h0 : x ≠ 0 := fun h => hx (by simp [h,N7_1H.marksF])
  have h := fn_forceWord k (fun i => (mark w .left i).2) (fun i => (mark w .right i).2) 0
    (order hw) (show x ∉ (code k w).jumps from (jumps_code hw k).symm ▸ hx) h0
  simpa only [code,sub_zero,funext (fun i : Fin w.left.length => congrArg Prod.fst (mark_left w i)),
    funext (fun i : Fin w.right.length => congrArg Prod.fst (mark_right w i)),
    funext (fun i : Fin w.left.length => congrArg Prod.snd (mark_left w i)),
    funext (fun i : Fin w.right.length => congrArg Prod.snd (mark_right w i)),Word.heights] using h

/-- Reconstruct a finite word from a Borel count and padded coordinate record. -/
def decode (p : BoundaryWord × ℝ) (k : ℝ) : Word :=
  wordOf (truncWord (flowLineNL p.1.fn p.1.jumps p.2) (flowLineNR p.1.fn p.1.jumps p.2) (flowPad k 0 p))

theorem measurable_decode (k : ℝ) : Measurable fun p => decode p k := by
  let G : PadWord × (ℕ × ℕ) → Word := fun p => wordOf (truncWord p.2.1 p.2.2 p.1)
  have hG : Measurable G := measurable_from_prod_countable_left fun n =>
    N4_6.measurable_wordOf.comp (measurable_truncWord n.1 n.2)
  exact hG.comp ((measurable_flowPad k 0).prodMk (measurable_flowLineNL.prodMk measurable_flowLineNR))

/-- A Borel version of the literal re-root operation on ordered words. -/
def root (k : ℝ) (w : Word) (x : ℝ) : Word := decode (code k w,x) k

theorem measurable_root (k : ℝ) : Measurable fun p : Word × ℝ => root k p.1 p.2 :=
  (measurable_decode k).comp (((measurable_code k).comp measurable_fst).prodMk measurable_snd)

/-- Equal labelled boundary data off the same changes give exactly equal
flow-line words including the two zero labels. -/
theorem root_eq_steps {w : Word} (hw : w.ordered) (k x : ℝ) :
    root k w x = (N7_1H.stepsOf k w).word k x 0 := by
  have he : ∀ y ∉ N7_1H.marksF w, (code k w).fn y = w.heights k y := fun _ hy => fn_code hw k hy
  have hL := Restart.leftLim_congr he
  have hR := Restart.rightLim_congr he
  have hJ : jumpSet (code k w).fn (code k w).jumps = jumpSet (w.heights k) (N7_1H.marksF w) := by
    rw [jumps_code hw k]
    exact Restart.jumpSet_congr he
  unfold root decode
  rw [truncWord_flowPad]
  simp only [wordOf,Steps.word,N7_1H.stepsOf,flowLineXL,flowLineXR,flowLineRhoL,flowLineRhoR,
    flowLineNL,flowLineNR,hJ,hL,hR]
  simp
  constructor <;> funext i <;> simp [Fin.cast,Fin.rev,hJ]
  all_goals constructor <;> first | rfl | congr 1 <;> rfl

end IGBlueprint.Lib.N42_1RootCode

#print axioms IGBlueprint.Lib.N42_1RootCode.measurable_root
#print axioms IGBlueprint.Lib.N42_1RootCode.root_eq_steps

/-! Measurable readings for the actual finite labelled force word, allowing
random list lengths. The regularized closed coordinates agree with the
original coordinates on every continuous stage. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1WordReads

open N2_3KK InteractingSLE.Exist.Staged

/-- Both original list lengths are measurable. -/
theorem measurable_lengths : Measurable fun w : Word => (w.left.length,w.right.length) :=
  (measurable_length measurable_left_get).prodMk (measurable_length measurable_right_get)

/-- A family of observations defined for each pair of finite mark counts
can be read measurably on arbitrary words. -/
theorem measurable_of_fixed_counts {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y]
    {f : A × Word → Y}
    (hf : ∀ nL nR : ℕ, Measurable fun p : A × WordData nL nR => f (p.1,wordOf p.2)) :
    Measurable f := by
  let G : (A × Word) × (ℕ × ℕ) → Y := fun p => f (p.1.1,wordOf (encN p.2.1 p.2.2 p.1.2))
  have hG : Measurable G := measurable_from_prod_countable_left fun n =>
    (hf n.1 n.2).comp (measurable_fst.prodMk ((measurable_encN n.1 n.2).comp measurable_snd))
  have hlen := measurable_lengths.comp (measurable_snd : Measurable (Prod.snd : A × Word → Word))
  have he : f = fun p => G (p,(p.2.left.length,p.2.right.length)) := by
    funext p
    simp [G,encN_self,wordOf_wdOf]
  rw [he]
  exact hG.comp (measurable_id.prodMk hlen)

/-- The two side cumulatives are measurable, jointly with the radius. -/
theorem measurable_cum (s : Side) : Measurable fun p : ℝ × Word => p.2.cum s p.1 := by
  apply measurable_of_fixed_counts
  intro nL nR
  cases s with
  | left =>
    have he : (fun p : ℝ × WordData nL nR => (wordOf p.2).cum .left p.1) =
        fun p => ∑ i : Fin nL, if |p.2.1.1 i| ≤ p.1 then p.2.2.1 i else 0 := by
      funext p
      simp [wordOf,N61_1.cum_eq,Word.atSide,Side.select,List.sum_ofFn]
    rw [he]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (((measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_fst.comp measurable_snd))).abs) measurable_fst
    · exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  | right =>
    have he : (fun p : ℝ × WordData nL nR => (wordOf p.2).cum .right p.1) =
        fun p => ∑ i : Fin nR, if |p.2.1.2 i| ≤ p.1 then p.2.2.2 i else 0 := by
      funext p
      simp [wordOf,N61_1.cum_eq,Word.atSide,Side.select,List.sum_ofFn]
    rw [he]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (((measurable_pi_apply i).comp (measurable_snd.comp
        (measurable_fst.comp measurable_snd))).abs) measurable_fst
    · exact (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Adding one observed label to a finite list is measurable. -/
theorem measurable_cons_label {A : Type} [MeasurableSpace A] {l : A → Marks}
    (hl : ∀ i : ℕ, Measurable fun a => (l a)[i]?) {v : A → ℝ × ℝ} (hv : Measurable v) :
    Measurable (fun a => v a :: l a) := by
  apply StageLaw.measurable_of_comap
  apply measurable_pi_iff.2
  intro i
  cases i with
  | zero => simpa using N21_3.measurable_some_comp hv
  | succ i => simpa using hl i

/-- A turn adds its two zero labels by a Borel word map. -/
theorem measurable_add_zero_labels : Measurable fun p : ℝ × Word =>
    (⟨(0,-p.1)::p.2.left,(0,p.1)::p.2.right⟩ : Word) := by
  apply StageLaw.measurable_of_comap
  exact (measurable_cons_label (fun i => (measurable_left_get i).comp measurable_snd)
    (measurable_const.prodMk measurable_fst.neg)).prodMk
    (measurable_cons_label (fun i => (measurable_right_get i).comp measurable_snd)
      (measurable_const.prodMk measurable_fst))

/-- Stage driver and force coordinate paths are Borel at every fixed time. -/
theorem measurable_drive_obs : Measurable fun a : Stage =>
    (a.W,a.V,a.life,decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
  (comap_measurable (fun a : Drive => (a.W,a.V,a.life,decide (Continuous a.W ∧
    ∀ s i, Continuous (a.V s i))))).comp (measurable_fst.comp PathMeasurable.measurable_obs)

/-- Evaluation of the all-sample continuous representative of the retained
position is jointly measurable with the time. -/
theorem measurable_Wtime : Measurable fun p : Stage × ℝ≥0 => StageLaw.reg p.1.W p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.reg a.W t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_reg fun r =>
      (measurable_pi_apply r).comp (measurable_fst.comp measurable_drive_obs))
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_reg a.W) h).comp
    measurable_swap

theorem measurable_Vtime (s : Side) (i : ℕ) :
    Measurable fun p : Stage × ℝ≥0 => StageLaw.reg (p.1.V s i) p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.reg (a.V s i) t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_reg fun r =>
      (measurable_pi_apply r).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp
        ((measurable_fst.comp measurable_snd).comp measurable_drive_obs))))
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_reg (a.V s i)) h).comp
    measurable_swap

/-- The actual restarted word with total regularized coordinate reads. -/
def rewordC (a : Stage) (w : Word) (t : ℝ≥0) : Word :=
  ⟨List.ofFn fun i : Fin w.left.length => (StageLaw.reg (a.V .left i) t-StageLaw.reg a.W t,w.ρL i),
    List.ofFn fun i : Fin w.right.length => (StageLaw.reg (a.V .right i) t-StageLaw.reg a.W t,w.ρR i)⟩

theorem rewordC_eq {a : Stage} {w : Word} (hf : a.toDrive.frozen w) (t : ℝ≥0) :
    rewordC a w t=a.reword w t := by
  unfold rewordC Stage.reword
  simp_rw [StageLaw.reg_eq hf.1,StageLaw.reg_eq (hf.2.1 _ _)]
  rfl

/-- The restarted word is a measurable function of the stage, duration and
old word, with the correct representative on continuous samples. -/
theorem measurable_rewordC : Measurable fun p : (Stage × ℝ≥0) × Word => rewordC p.1.1 p.2 p.1.2 := by
  apply measurable_of_fixed_counts
  intro nL nR
  let D (p : (Stage × ℝ≥0) × WordData nL nR) : WordData nL nR :=
    ((fun i => StageLaw.reg (p.1.1.V .left i) p.1.2-StageLaw.reg p.1.1.W p.1.2,
      fun j => StageLaw.reg (p.1.1.V .right j) p.1.2-StageLaw.reg p.1.1.W p.1.2),p.2.2)
  have hD : Measurable D := by
    refine ((measurable_pi_iff.2 fun i => ?_).prodMk (measurable_pi_iff.2 fun j => ?_)).prodMk
      (measurable_snd.comp measurable_snd)
    · exact ((measurable_Vtime .left i).sub measurable_Wtime).comp measurable_fst
    · exact ((measurable_Vtime .right j).sub measurable_Wtime).comp measurable_fst
  convert N4_6.measurable_wordOf.comp hD using 1
  funext p
  unfold rewordC wordOf D
  congr 1
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [Word.ρL]
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [Word.ρR]


/-- The padded mark at each natural index of the word is a Borel read. -/
theorem measurable_getD (s : Side) (i : ℕ) :
    Measurable fun w : Word => (w.atSide s).getD i (0,0) := by
  cases s
  · simpa [Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_left_get i)
  · simpa [Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_right_get i)

/-- A finite word's next forward vertex is the infimum of the Borel
positive-distance readings of its padded labels. -/
theorem forward_distance_eq (w : Word) (s : Side) :
    sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) =
      ⨅ i : ℕ, if s.sign*((w.atSide s).getD i (0,0)).1>0 then
        ENNReal.ofReal |((w.atSide s).getD i (0,0)).1| else ⊤ := by
  apply le_antisymm
  · refine le_iInf fun i => ?_
    split_ifs with hi
    · by_cases h : i < (w.atSide s).length
      · have he : (w.atSide s).getD i (0,0) = (w.atSide s)[i] := by simp [List.getD_eq_getElem?_getD,h]
        rw [he] at hi ⊢
        apply sInf_le
        let p := (w.atSide s)[i]
        have hp : p ∈ w.atSide s := List.getElem_mem h
        exact ⟨_,⟨⟨p.2,by change p ∈ w.atSide s; exact hp⟩,hi⟩,rfl⟩
      · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.2 (le_of_not_gt h)] at hi
    · exact le_top
  · refine le_sInf ?_
    rintro _ ⟨x,⟨⟨v,hv⟩,hs⟩,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.1 hv
    have he : (w.atSide s).getD i (0,0) = (x,v) := by
      rw [List.getD_eq_getElem?_getD]
      simpa [List.get_eq_getElem] using hi
    refine (iInf_le _ (i:ℕ)).trans_eq ?_
    rw [he]
    exact if_pos hs

/-- The literal forward distance is measurable on every word. -/
theorem measurable_forward_distance (s : Side) :
    Measurable fun w : Word => sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) := by
  simp_rw [forward_distance_eq]
  apply Measurable.iInf
  intro i
  have hm := measurable_fst.comp (measurable_getD s i)
  exact Measurable.ite (measurableSet_lt measurable_const (hm.const_mul _))
    (ENNReal.measurable_ofReal.comp hm.abs) measurable_const

/-- The original step heights are jointly measurable in the word and
real evaluation coordinate. -/
theorem measurable_heights (k : ℝ) : Measurable fun p : ℝ × Word => p.2.heights k p.1 := by
  apply measurable_of_fixed_counts
  intro nL nR
  have he : (fun p : ℝ × WordData nL nR => (wordOf p.2).heights k p.1) = fun p =>
      if p.1<0 then -lam k*(1+∑ i : Fin nL, if p.1<p.2.1.1 i then p.2.2.1 i else 0)
      else lam k*(1+∑ j : Fin nR, if p.2.1.2 j≤p.1 then p.2.2.2 j else 0) := by
    funext p
    rw [N7_1H.heights_eq]
    simp [wordOf,List.sum_ofFn,List.map_ofFn,lam,InteractingSLE.sleLambda]
  rw [he]
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_const)
  · apply Measurable.const_mul
    apply Measurable.const_add
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_fst ((measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_fst.comp measurable_snd)))
    · exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · apply Measurable.const_mul
    apply Measurable.const_add
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le ((measurable_pi_apply j).comp (measurable_snd.comp
        (measurable_fst.comp measurable_snd))) measurable_fst
    · exact (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

end IGBlueprint.Lib.N42_1WordReads

#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_cum
#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_add_zero_labels
#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_rewordC

#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_forward_distance
#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_heights

/-! A Borel reconstruction of the next outward record from the previous
record and the retained event, using only the disclosed stopped stage. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordUpdate

open N42_1OutwardCode N42_1ChartRead N42_1RecordOperations
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev Core := Curve × Word × C(K,Sph)
abbrev Input := RecordCode × EventCode

def previous (r : RecordCode) : Core :=
  (r.2.2.2.1,decodeWord r.2.2.2.2.1,r.2.2.2.2.2.2)

theorem measurable_previous : Measurable previous :=
  measurable_snd.snd.snd.fst.prodMk ((measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk
    measurable_snd.snd.snd.snd.snd.snd)

def turn (k : ℝ) (p : Input) : Word :=
  let d := (p.2.1-p.1.2.2.1)*chi k/lam k
  ⟨(0,-d)::(previous p.1).2.1.left,(0,d)::(previous p.1).2.1.right⟩

theorem measurable_turn (k : ℝ) : Measurable (turn k) :=
  (N42_1WordReads.measurable_add_zero_labels).comp
    (((measurable_snd.fst.sub measurable_fst.snd.snd.fst).mul_const (chi k) |>.div_const (lam k)).prodMk
      (measurable_previous.comp measurable_fst).snd.fst)

def stage (e : EventCode) : Stage := N42_1StageCode.decode e.2.1.2

theorem measurable_stage : Measurable stage := N42_1StageCode.measurable_decode.comp measurable_snd.fst.snd

def duration (p : Input) : ℝ≥0∞ := p.2.2.2.2.1

theorem measurable_duration : Measurable duration := measurable_snd.snd.snd.snd.fst

def time (p : Input) : ℝ≥0 := (duration p).toNNReal

theorem measurable_time : Measurable time := ENNReal.measurable_toNNReal.comp measurable_duration

def side (e : EventCode) : Side := if e.2.2.1=1 then .left else .right

theorem measurable_side : Measurable side := (measurable_from_nat (f := fun n => if n=1 then Side.left else Side.right)).comp measurable_snd.snd.fst

def distance (p : Input) : ℝ := (side p.2).sign*(duration p).toReal

theorem measurable_distance : Measurable distance :=
  ((measurable_from_top : Measurable Side.sign).comp (measurable_side.comp measurable_snd)).mul
    (ENNReal.measurable_toReal.comp measurable_duration)

/-- The new curve in the previous half-plane chart. -/
def piece (p : Input) : Curve :=
  if p.2.2.1.1 then
    if duration p = ⊤ then Curve.ofRaw (PathMeasurable.raw (stage p.2))
    else N42_1StageCurve.segment (stage p.2) (time p)
  else if duration p = ⊤ then alongRay (side p.2)
    else Curve.ofRaw (rawLine (distance p))

/-- The four coordinates needed for a new curve piece have a small
product type, independent of the size of the retained history. -/
abbrev PieceData := Bool × Stage × ℝ≥0∞ × Side

def pieceData (p : Input) : PieceData :=
  (p.2.2.1.1,stage p.2,duration p,side p.2)

theorem measurable_pieceData : Measurable pieceData :=
  measurable_snd.snd.fst.fst.prodMk ((measurable_stage.comp measurable_snd).prodMk
    (measurable_duration.prodMk (measurable_side.comp measurable_snd)))

def pieceFrom (p : PieceData) : Curve :=
  if p.1 then
    if p.2.2.1=⊤ then Curve.ofRaw (PathMeasurable.raw p.2.1)
    else N42_1StageCurve.segment p.2.1 p.2.2.1.toNNReal
  else if p.2.2.1=⊤ then alongRay p.2.2.2
    else Curve.ofRaw (rawLine (p.2.2.2.sign*p.2.2.1.toReal))

theorem measurable_pieceFrom : Measurable pieceFrom := by
  apply Measurable.ite (measurable_fst (measurableSet_singleton true))
  · apply Measurable.ite (measurable_snd.snd.fst (measurableSet_singleton ⊤))
    · exact CurveBorel.continuous_ofRaw.measurable.comp (PathMeasurable.measurable_raw.comp measurable_snd.fst)
    · exact N42_1StageCurve.measurable_segment.comp (measurable_snd.fst.prodMk
        (ENNReal.measurable_toNNReal.comp measurable_snd.snd.fst))
  · apply Measurable.ite (measurable_snd.snd.fst (measurableSet_singleton ⊤))
    · exact (measurable_from_top : Measurable alongRay).comp measurable_snd.snd.snd
    · exact CurveBorel.continuous_ofRaw.measurable.comp (measurable_rawLine.comp
        (((measurable_from_top : Measurable Side.sign).comp measurable_snd.snd.snd).mul
          (ENNReal.measurable_toReal.comp measurable_snd.snd.fst)))

theorem measurable_piece : Measurable piece := by
  change Measurable (pieceFrom ∘ pieceData)
  exact measurable_pieceFrom.comp measurable_pieceData

/-- Only finite durations change the active chart and current force word. -/
def nextWord (k : ℝ) (p : Input) : Word :=
  if duration p=⊤ then (previous p.1).2.1
  else if p.2.2.1.1 then N42_1WordReads.rewordC (stage p.2) (turn k p) (time p)
  else N42_1RootCode.root k (turn k p) (distance p)

/-- The prior word, turned word and retained stage suffice for the
new word calculation. -/
abbrev NextWordData := ℝ≥0∞ × Bool × Word × Word × Stage × ℝ

def nextWordData (k : ℝ) (p : Input) : NextWordData :=
  (duration p,p.2.2.1.1,(previous p.1).2.1,turn k p,stage p.2,distance p)

theorem measurable_nextWordData (k : ℝ) : Measurable (nextWordData k) :=
  measurable_duration.prodMk (measurable_snd.snd.fst.fst.prodMk
    (((measurable_previous.comp measurable_fst).snd.fst).prodMk
      ((measurable_turn k).prodMk ((measurable_stage.comp measurable_snd).prodMk measurable_distance))))

def wordFrom (k : ℝ) (p : NextWordData) : Word :=
  if p.1=⊤ then p.2.2.1
  else if p.2.1 then N42_1WordReads.rewordC p.2.2.2.2.1 p.2.2.2.1 p.1.toNNReal
  else N42_1RootCode.root k p.2.2.2.1 p.2.2.2.2.2

theorem measurable_wordFrom (k : ℝ) : Measurable (wordFrom k) := by
  apply Measurable.ite (measurable_fst (measurableSet_singleton ⊤)) measurable_snd.snd.fst
  apply Measurable.ite (measurable_snd.fst (measurableSet_singleton true))
  · exact N42_1WordReads.measurable_rewordC.comp
      ((measurable_snd.snd.snd.snd.fst.prodMk (ENNReal.measurable_toNNReal.comp measurable_fst)).prodMk
        measurable_snd.snd.snd.fst)
  · exact (N42_1RootCode.measurable_root k).comp
      (measurable_snd.snd.snd.fst.prodMk measurable_snd.snd.snd.snd.snd)

theorem measurable_nextWord (k : ℝ) : Measurable (nextWord k) := by
  change Measurable (wordFrom k ∘ nextWordData k)
  exact (measurable_wordFrom k).comp (measurable_nextWordData k)

def nextChart (p : Input) : C(K,Sph) :=
  let F := (previous p.1).2.2
  if duration p = ⊤ then F else
    compCode (F,if p.2.2.1.1 then N42_1StageChartCode.chartCode (stage p.2) (time p)
      else translateCode (distance p))

theorem measurable_nextChart : Measurable nextChart := by
  have hF := (measurable_previous.comp (measurable_fst : Measurable (Prod.fst : Input → RecordCode))).snd.snd
  apply Measurable.ite (measurable_duration (measurableSet_singleton ⊤)) hF
  apply measurable_compCode.comp
  apply hF.prodMk
  apply Measurable.ite (measurable_snd.snd.fst.fst (measurableSet_singleton true))
  · exact N42_1StageChartCode.measurable_chartCode.comp ((measurable_stage.comp measurable_snd).prodMk measurable_time)
  · exact measurable_translateCode.comp measurable_distance

def append (p : Input) : LogCode :=
  N42_1ListCode.code (encodeEvent defaultEvent) (N42_1ListCode.decode p.1.1 ++ [p.2])

theorem measurable_append : Measurable append :=
  (N42_1ListCode.measurable_code _).comp (measurable_snoc.comp
    ((N42_1ListCode.measurable_decode.comp measurable_fst.fst).prodMk measurable_snd))

def update (k : ℝ) (p : Input) : RecordCode :=
  (append p,if p.2.2.2.2.2.2 then p.1.2.1+1 else p.1.2.1,p.2.1,
    N1_1J.joinC ((previous p.1).1,mapCurve (previous p.1).2.2 (piece p)),
    encodeWord (nextWord k p),decide (duration p=⊤),nextChart p)

theorem measurable_update (k : ℝ) : Measurable (update k) := by
  refine measurable_append.prodMk ?_
  refine (Measurable.ite (measurable_snd.snd.snd.snd.snd.snd (measurableSet_singleton true))
    (measurable_fst.snd.fst.add_const 1) measurable_fst.snd.fst).prodMk ?_
  refine measurable_snd.fst.prodMk ?_
  have h := measurable_previous.comp (measurable_fst : Measurable (Prod.fst : Input → RecordCode))
  refine (N1_1J.measurable_joinC.comp (h.fst.prodMk
    (measurable_mapCurve.comp (h.snd.snd.prodMk measurable_piece)))).prodMk ?_
  refine (measurable_encodeWord.comp (measurable_nextWord k)).prodMk ?_
  refine (show Measurable (fun p => decide (duration p=⊤)) from ?_).prodMk measurable_nextChart
  have he : (fun p : Input => decide (duration p=⊤)) = fun p => if duration p=⊤ then true else false := by
    funext p
    by_cases hp : duration p=⊤ <;> simp [hp]
  rw [he]
  exact Measurable.ite (measurable_duration (measurableSet_singleton ⊤)) measurable_const measurable_const

/-- The preceding log can be read from the new log, together with the
last newly disclosed event. -/
theorem decode_append (p : Input) : N42_1ListCode.decode (append p) = N42_1ListCode.decode p.1.1 ++ [p.2] :=
  N42_1ListCode.decode_code _ _

end IGBlueprint.Lib.N42_1RecordUpdate

#print axioms IGBlueprint.Lib.N42_1RecordUpdate.measurable_update
#print axioms IGBlueprint.Lib.N42_1RecordUpdate.decode_append

/-! The frozen connector field is the ordinary translated field, including
its constant height change, as used in the upstream staged flow-line law. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open InteractingSLE
open scoped Classical

namespace IGBlueprint.Lib.N42_1Translation

/-- The half plane is invariant under translation in the real direction. -/
theorem translation_image (x : ℝ) : (fun z : ℂ => z + x) '' H = H := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact Exist.add_real_mem_H hu x
  · intro hz
    refine ⟨z-x,?_,sub_add_cancel _ _⟩
    change z-x ∈ QuantumZipper.H
    simpa only [sub_eq_add_neg,Complex.ofReal_neg] using Exist.add_real_mem_H hz (-x)

/-- Exact agreement of the frozen distribution pull-back with the
translation map in the upstream flow-line law. -/
theorem pullAdd_translate (x c : ℝ) (h : HField) :
    pullAdd hWin (fun z => z+x) (fun _ => c) h = Exist.flowField x c h := by
  have hD (z : ℂ) : deriv (fun w : ℂ => w+x) z = 1 := by
    rw [deriv_add_const,deriv_id'']
  have hP : PullAdd (fun z : ℂ => z+x) (fun _ => c) h (Exist.flowField x c h) := by
    intro φ
    let ψ : HTest := Chart.pushTest (Exist.isConformal_shiftChart x) φ
    refine ⟨ψ,?_,?_,?_⟩
    · change tsupport (ψ : ℂ → ℝ) ⊆ (fun z : ℂ => z+x) '' H
      rw [translation_image]
      exact ψ.tsupport_subset
    · intro z hz
      rw [hD, norm_one, one_pow, mul_one]
      exact (Exist.pushTest_shiftChart_apply x φ (z+x)).trans (by rw [add_sub_cancel_right])
    · rw [Exist.flowField_apply,integral_const_mul]
  have hQ : PullAdd (fun z : ℂ => z+x) (fun _ => c) h
      (pullAdd hWin (fun z => z+x) (fun _ => c) h) := Classical.epsilon_spec ⟨_,hP⟩
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ,hψ,hread,he⟩ := hQ φ
  let ψ₀ : HTest := Chart.pushTest (Exist.isConformal_shiftChart x) φ
  have hEq : ψ = ψ₀ := by
    ext z
    by_cases hz : z ∈ H
    · have hz' : z-x ∈ H := by
        change z-x ∈ QuantumZipper.H
        simpa only [sub_eq_add_neg,Complex.ofReal_neg] using Exist.add_real_mem_H hz (-x)
      have hr := hread (z-x) hz'
      rw [hD,norm_one,one_pow,mul_one] at hr
      change ψ (z-x+x) = φ (z-x) at hr
      rw [sub_add_cancel] at hr
      exact hr.trans (Exist.pushTest_shiftChart_apply x φ z).symm
    · exact (ψ.zero_on_compl hz).trans (ψ₀.zero_on_compl hz).symm
  calc (pullAdd hWin (fun z => z+x) (fun _ => c) h) φ = h ψ + ∫ z,c*φ z := he
    _ = h ψ₀ + c * ∫ z,φ z := by rw [hEq,integral_const_mul]
    _ = Exist.flowField x c h φ := (Exist.flowField_apply x c h φ).symm

end IGBlueprint.Lib.N42_1Translation

#print axioms IGBlueprint.Lib.N42_1Translation.translation_image
#print axioms IGBlueprint.Lib.N42_1Translation.pullAdd_translate

/-! A retained finite stage has exactly the same chart, force labels
and directed initial segment as the original sample at its recorded stop. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StoppedRecord

open RootData N42_1ChartRead InteractingSLE

/-- Closed regularity of the actually retained stage. -/
theorem continuous_stopped {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hη : Continuous a.η) (t : ℝ≥0) :
    Continuous (stopped a t).W ∧ (∀ s i, Continuous ((stopped a t).V s i)) ∧ Continuous (stopped a t).η := by
  refine ⟨hW.comp (continuous_const.min continuous_id),fun s i => (hV s i).comp
    (continuous_const.min continuous_id),hη.comp (continuous_const.min continuous_id)⟩

/-- The literal closed stage has the original driver through the stop. -/
theorem realDriver_eqOn (a : Stage) (t : ℝ≥0) :
    EqOn (stopped a t).toDrive.realDriver a.toDrive.realDriver (Icc 0 (t:ℝ)) := by
  intro r hr
  change a.W (min t r.toNNReal) = a.W r.toNNReal
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]

/-- The Borel chart of the stopped prefix reads the original selected
closed chart, including its terminal boundary values. -/
theorem chartCode_stopped_eq {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0) (t : ℝ≥0)
    (hc : ContinuousOn (a.zipChart t) (closure half))
    (he : ∀ z∈H, a.zipChart t (pt z)=pt (a.unzip t z)) (z : K) :
    N42_1StageChartCode.chartCode (stopped a t) t z = a.zipChart t z := by
  let b := stopped a t
  have hWb : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have h0b : b.W 0=0 := by simp [b,RootData.stopped,Drive.stopW,h0]
  have hWa := hW.comp continuous_real_toNNReal
  have hWb' := hWb.comp continuous_real_toNNReal
  have heq : EqOn (b.unzip t) (a.unzip t) H := by
    intro x hx
    exact LP.fwdMapInv_eq_of_eqOn_Icc hWb' hWa (by simpa [Drive.realDriver] using h0b)
      (by simpa [Drive.realDriver] using h0) t.coe_nonneg (realDriver_eqOn a t) hx
  have hbc : ∃ f : SphereMap, ContinuousOn f (closure half) ∧ ∀ x ∈ H, f (pt x) = pt (b.unzip t x) :=
    ⟨a.zipChart t,hc,fun x hx => (he x hx).trans (congrArg pt (heq hx)).symm⟩
  have hb : ContinuousOn (b.zipChart t) (closure half) ∧ ∀ x ∈ H, b.zipChart t (pt x) = pt (b.unzip t x) :=
    Classical.epsilon_spec hbc
  have hsame : EqOn (b.zipChart t) (a.zipChart t) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hb.1 hc subset_closure le_rfl
    rintro _ ⟨x,hx,rfl⟩
    rw [hb.2 x hx,he x hx,heq hx]
  rw [N42_1StageChartCode.chartCode_eq hWb h0b t hb.1 hb.2]
  exact hsame z.2

/-- Rewording at the retained finite lifetime gives the original labels. -/
theorem reword_stopped_eq {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (w : Word) (t : ℝ≥0) : N42_1WordReads.rewordC (stopped a t) w t = a.reword w t := by
  have hw : Continuous (stopped a t).W := hW.comp (continuous_const.min continuous_id)
  have hv (s : Side) (i : ℕ) : Continuous ((stopped a t).V s i) := (hV s i).comp (continuous_const.min continuous_id)
  unfold N42_1WordReads.rewordC Stage.reword
  simp_rw [StageLaw.reg_eq hw,StageLaw.reg_eq (hv _ _)]
  simp [RootData.stopped,Drive.stopW,Drive.left,Drive.right]

/-- The Borel segment of the retained prefix equals the original segment. -/
theorem segment_stopped_eq {a : Stage} (hη : Continuous a.η) (t : ℝ≥0) :
    N42_1StageCurve.segment (stopped a t) t = a.segment t := by
  rw [N42_1StageCurve.segment_eq (RootData.stopped a t) t (show Continuous (RootData.stopped a t).η from
    hη.comp (continuous_const.min continuous_id))]
  unfold Stage.segment
  apply N1_2.ofFun_congr
  intro s hs
  change pt (a.η (min t ((t:ℝ)*s).toNNReal)) = pt (a.η ((t:ℝ)*s).toNNReal)
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hs.2))]

end IGBlueprint.Lib.N42_1StoppedRecord

#print axioms IGBlueprint.Lib.N42_1StoppedRecord.chartCode_stopped_eq
#print axioms IGBlueprint.Lib.N42_1StoppedRecord.reword_stopped_eq
#print axioms IGBlueprint.Lib.N42_1StoppedRecord.segment_stopped_eq

/-! The same retained driver chart and actual unshifted field are used
for the next launch. Infinite completion keeps the field unchanged. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FieldUpdate

open N42_1RecordUpdate InteractingSLE InteractingSLE.Exist.StagedLaw QuantumZipper

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- Active-field update is jointly Borel in the recorded stop and prior
field. The full completion has no further active component. -/
def field (k : ℝ) (p : Input × HField) : HField :=
  if duration p.1=⊤ then p.2
  else if p.1.2.2.1.1 then
    recField k (recOf (time p.1:ℝ≥0∞) (N42_1StageChartCode.driver (stage p.1.2))) p.2
  else InteractingSLE.Exist.flowField (distance p.1) 0 p.2

/-- The retained duration, event kind, stage, advance distance and
field determine the update independently of the earlier code. -/
abbrev FieldData := ℝ≥0∞ × Bool × Stage × ℝ × HField

def fieldData (p : Input × HField) : FieldData :=
  (duration p.1,p.1.2.2.1.1,stage p.1.2,distance p.1,p.2)

theorem measurable_fieldData : Measurable fieldData :=
  (measurable_duration.comp measurable_fst).prodMk (measurable_fst.snd.snd.fst.fst.prodMk
    ((measurable_stage.comp measurable_fst.snd).prodMk
      ((measurable_distance.comp measurable_fst).prodMk measurable_snd)))

def fieldFrom (k : ℝ) (p : FieldData) : HField :=
  if p.1=⊤ then p.2.2.2.2
  else if p.2.1 then
    recField k (recOf (p.1.toNNReal:ℝ≥0∞) (N42_1StageChartCode.driver p.2.2.1)) p.2.2.2.2
  else InteractingSLE.Exist.flowField p.2.2.2.1 0 p.2.2.2.2

theorem measurable_fieldFrom (k : ℝ) : Measurable (fieldFrom k) := by
  apply Measurable.ite (measurable_fst (measurableSet_singleton ⊤)) measurable_snd.snd.snd.snd
  apply Measurable.ite (measurable_snd.fst (measurableSet_singleton true))
  · apply (measurable_recField k).comp
    apply Measurable.prodMk _ measurable_snd.snd.snd.snd
    apply InteractingSLE.Theorem14.GW2Schedule.measurable_recOf_joint
    · exact N42_1StageChartCode.measurable_driver.comp measurable_snd.snd.fst
    · intro p
      exact InteractingSLE.Theorem14.StagedReg.isRegularDriver_regularize ⊤ _
    · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_toNNReal.comp measurable_fst)
  · exact measurable_flowField_uncurry.comp measurable_snd.snd.snd

theorem measurable_field (k : ℝ) : Measurable (field k) := by
  change Measurable (fieldFrom k ∘ fieldData)
  exact (measurable_fieldFrom k).comp measurable_fieldData

/-- A closed chart code uses only the driver prefix, so the recorded
field is the same original field pulled back at the retained time. -/
theorem field_of_stopped {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0)
    (t : ℝ≥0) (k : ℝ) (h : HField) :
    recField k (recOf (t:ℝ≥0∞) (N42_1StageChartCode.driver (RootData.stopped a t))) h = a.active k h t := by
  let b := RootData.stopped a t
  have hWb : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have h0b : b.W 0=0 := by simp [b,RootData.stopped,Drive.stopW,h0]
  rw [N42_1StageChartCode.driver_eq hWb h0b]
  let R := recOf (t:ℝ≥0∞) (b.W,⊤)
  have ht : rtime R = (t:ℝ) := by dsimp [R]; rw [rtime_recOf_coe]; simp
  have hp : EqOn b.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := by
    intro s hs
    have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have hh := Theorem14.GW2TipSystem.Gm.rdrv_recOfDriver (q₀ := t) hWb h0b s.toNNReal
    rw [min_eq_left hs',Theorem14.GW2TipSystem.Gm.recOfDriver_eq_recOf] at hh
    rw [Real.coe_toNNReal _ hs.1] at hh
    simpa [R,Drive.realDriver] using hh.symm
  have hEq : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) :=
    (N42_1StoppedRecord.realDriver_eqOn a t).symm.trans hp
  have hc := hW.comp continuous_real_toNNReal
  have hz : a.toDrive.realDriver 0=0 := by simpa [Drive.realDriver] using h0
  have hu : EqOn (a.unzip t) (fwdMapInv (rdrv R) (rtime R)) H := by
    intro z hz'
    rw [ht]
    exact LP.fwdMapInv_eq_of_eqOn_Icc hc (continuous_rdrv R) hz (rdrv_zero R) t.coe_nonneg hEq hz'
  have hlog (z : ℂ) : logDerivFwd a.toDrive.realDriver t z = logDerivFwd (rdrv R) (rtime R) z := by
    rw [ht]
    unfold logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Ito.fwdMap_congr_of_eqOn_of_le hEq hs.2]
  have hfields : a.active k h t = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
      (fun z => chi k * (logDerivFwd (rdrv R) (rtime R) (fwdMapInv (rdrv R) (rtime R) z)).im) h := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on h hu
    intro z hz'
    dsimp only
    rw [hu hz',hlog]
  rw [hfields]
  change recField k R h = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
    (fun z => chi k * N37_3.logTerm (rdrv R) (rtime R) z) h
  rw [N37_3.pullAdd_eq_chartTransport (continuous_rdrv R) (rdrv_zero R) (rtime_nonneg R)]
  unfold recField
  simp only [recChart_eq]
  rfl

end IGBlueprint.Lib.N42_1FieldUpdate

#print axioms IGBlueprint.Lib.N42_1FieldUpdate.measurable_field

#print axioms IGBlueprint.Lib.N42_1FieldUpdate.field_of_stopped

/-! The next event is Borel in the previous disclosed record and the
actual unshifted active field. The stage is regularized on exceptional
samples and unchanged whenever all its coordinates are continuous. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1EventRead

open N42_1OutwardCode N42_1RecordUpdate

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev State := RecordCode × HField

/-- A measurable event has a measurable Boolean indicator. -/
theorem measurable_decision {A : Type} [MeasurableSpace A] {p : A → Prop} [DecidablePred p]
    (hp : MeasurableSet {a | p a}) : Measurable fun a => decide (p a) := by
  have he : (fun a => decide (p a)) = fun a => if p a then true else false := by
    funext a
    by_cases ha : p a <;> simp [ha]
  rw [he]
  exact Measurable.ite hp measurable_const measurable_const

def turnWord (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : Word :=
  let δ := (i.θ-r.2.2.1)*chi k/lam k
  ⟨(0,-δ)::(previous r).2.1.left,(0,δ)::(previous r).2.1.right⟩

theorem measurable_turnWord (k : ℝ) (i : BoundaryTurn) : Measurable (turnWord k i) :=
  N42_1WordReads.measurable_add_zero_labels.comp
    ((((measurable_const.sub measurable_snd.snd.fst).mul_const (chi k)).div_const (lam k)).prodMk
      measurable_previous.snd.fst)

/-- On each ordered word this is the literal continuation decision. -/
def ready (w : Word) : Prop := -2 < w.cum .left 0 ∧ -2 < w.cum .right 0

theorem measurableSet_ready : MeasurableSet {w | ready w} :=
  (measurableSet_lt measurable_const ((N42_1WordReads.measurable_cum .left).comp
    (measurable_const.prodMk measurable_id))).inter
    (measurableSet_lt measurable_const ((N42_1WordReads.measurable_cum .right).comp
      (measurable_const.prodMk measurable_id)))

theorem ready_eq {w : Word} (hw : w.ordered) : ready w ↔ w.ready := by
  unfold ready Word.ready
  rw [N15_1.threshold_iff_cum]
  simp [hw,not_le]

/-- Use the actual sampler, with a Borel all-sample continuous version. -/
def launch (k : ℝ) (i : BoundaryTurn) (p : State) : Stage :=
  N42_1StageCode.decode (N42_1StageCode.encode (sampleStage (k,turnWord k i p.1,shift p.2 (i.θ*chi k))))

theorem measurable_launch (k : ℝ) (i : BoundaryTurn) : Measurable (launch k i) :=
  N42_1StageCode.measurable_decode.comp (N42_1StageCode.measurable_encode.comp
    (N42_1Sampler.sampler_sampleStage.1.comp (measurable_const.prodMk
      (((measurable_turnWord k i).comp measurable_fst).prodMk
        ((N25_2.measurable_add_fld _).comp measurable_snd)))))

theorem launch_cont (k : ℝ) (i : BoundaryTurn) (p : State) : N37_3Kl.AllCont (launch k i p) := by
  obtain ⟨hW,hV,hη⟩ := N42_1StageCode.continuous_decode (N42_1StageCode.encode
    (sampleStage (k,turnWord k i p.1,shift p.2 (i.θ*chi k))))
  exact ⟨⟨hW,hV⟩,hη⟩

def testTime (k : ℝ) (i : BoundaryTurn) (p : State) : ℝ≥0∞ :=
  i.test (decodeLog p.1.1) (launch k i p)

theorem measurable_testTime (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (testTime k i) :=
  hi.1.comp ((measurable_decodeLog.comp measurable_fst.fst).prodMk (measurable_launch k i))

def cap (k : ℝ) (i : BoundaryTurn) (p : State) : ℝ≥0∞ := min (testTime k i p) (launch k i p).life

theorem measurable_cap (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (cap k i) :=
  (measurable_testTime k i hi).min (PathMeasurable.measurable_life.comp (measurable_launch k i))

def retained (k : ℝ) (i : BoundaryTurn) (p : State) : Stage :=
  if cap k i p=⊤ then launch k i p else RootData.stopped (launch k i p) (cap k i p).toNNReal

theorem measurable_retained (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (retained k i) :=
  Measurable.ite (measurable_cap k i hi (measurableSet_singleton ⊤)) (measurable_launch k i)
    (N37_3Kl.measurable_stopped_at (measurable_launch k i) (launch_cont k i)
      (ENNReal.measurable_toNNReal.comp (measurable_cap k i hi)))

def flowEvent (k : ℝ) (i : BoundaryTurn) (p : State) : EventCode :=
  (i.θ,(true,N42_1StageCode.encode (retained k i p)),0,cap k i p,
    decide ((launch k i p).life ≤ testTime k i p),decide (testTime k i p ≤ (launch k i p).life))

theorem measurable_flowEvent (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (flowEvent k i) := by
  have hl := PathMeasurable.measurable_life.comp (measurable_launch k i)
  have ht := measurable_testTime k i hi
  exact measurable_const.prodMk ((measurable_const.prodMk (N42_1StageCode.measurable_encode.comp
    (measurable_retained k i hi))).prodMk (measurable_const.prodMk ((measurable_cap k i hi).prodMk
    ((measurable_decision (measurableSet_le hl ht)).prodMk (measurable_decision (measurableSet_le ht hl))))))

/-- The literal inactive side is selected from the disclosed cumulatives. -/
def forward (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : Side := Outward.forward (turnWord k i r) i.atTie

theorem measurable_forward (k : ℝ) (i : BoundaryTurn) : Measurable (forward k i) := by
  unfold forward Outward.forward
  exact Measurable.ite (measurableSet_le ((N42_1WordReads.measurable_cum i.atTie).comp
    (measurable_const.prodMk (measurable_turnWord k i))) measurable_const) measurable_const measurable_const

def length (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : ℝ≥0∞ :=
  Outward.lengthToVertex (turnWord k i r) (forward k i r)

theorem measurable_length (k : ℝ) (i : BoundaryTurn) : Measurable (length k i) := by
  have he : length k i = fun r => if forward k i r=.left then Outward.lengthToVertex (turnWord k i r) .left
      else Outward.lengthToVertex (turnWord k i r) .right := by
    funext r
    cases hs : forward k i r <;> simp [length,hs]
  rw [he]
  exact Measurable.ite ((measurable_forward k i) (show MeasurableSet ({Side.left} : Set Side) from trivial))
    ((N42_1WordReads.measurable_forward_distance .left).comp (measurable_turnWord k i))
    ((N42_1WordReads.measurable_forward_distance .right).comp (measurable_turnWord k i))

def walkTime (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : ℝ≥0∞ := i.walk (decodeLog r.1) (forward k i r)

theorem measurable_walkTime (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (walkTime k i) :=
  hi.2.1.comp ((measurable_decodeLog.comp measurable_fst).prodMk (measurable_forward k i))

def walkEvent (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : EventCode :=
  (i.θ,(false,N42_1StageCode.encode default),if forward k i r=.left then 1 else 2,
    min (walkTime k i r) (length k i r),decide (length k i r ≤ walkTime k i r),
    decide (walkTime k i r ≤ length k i r))

theorem measurable_walkEvent (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (walkEvent k i) := by
  have hl := measurable_length k i
  have ht := measurable_walkTime k i hi
  exact measurable_const.prodMk (measurable_const.prodMk
    ((Measurable.ite ((measurable_forward k i) (show MeasurableSet ({Side.left} : Set Side) from trivial)) measurable_const measurable_const).prodMk
      ((ht.min hl).prodMk ((measurable_decision (measurableSet_le hl ht)).prodMk
        (measurable_decision (measurableSet_le ht hl))))))

def event (k : ℝ) (i : BoundaryTurn) (p : State) : EventCode :=
  if ready (turnWord k i p.1) then flowEvent k i p else walkEvent k i p.1

theorem measurable_event (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (event k i) :=
  Measurable.ite (((measurable_turnWord k i).comp measurable_fst) measurableSet_ready)
    (measurable_flowEvent k i hi) ((measurable_walkEvent k i hi).comp measurable_fst)

end IGBlueprint.Lib.N42_1EventRead

#print axioms IGBlueprint.Lib.N42_1EventRead.measurable_event
#print axioms IGBlueprint.Lib.N42_1EventRead.ready_eq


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
  congr 1
  funext z
  by_cases hz : z ∈ closure half
  · rw [eval,dif_pos hz,if_pos hz]
    exact hF ⟨z,hz⟩
  · simp [eval,hz]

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
  refine ⟨appended_eq hr e,?_,?_,?_,?_,?_,hF⟩
  · change (if e.used then r.2.1+1 else r.2.1) = if τ≤L then c.index+1 else c.index
    rw [hr.2.1]
    simp [e]
  · exact hθ.symm
  · change (update 0 (r,encodeEvent e)).2.2.2.1 = d.past
    rw [joined_eq hr hc he hq hj,hd]
  · exact congrArg encodeWord hw
  · rfl

end IGBlueprint.Lib.N42_1RecordAgreement

#print axioms IGBlueprint.Lib.N42_1RecordAgreement.info_eq
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.matches_push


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
  unfold atIndex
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


/-! Replayed chart transports can be composed on the half-plane.
Their output depends, for each fixed actual prior record, only on the
restriction of the original field to the active open image. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1ReplayLocal

open N42_1Replay N42_1OutwardCode

def composite (f : EventCode → ℂ → ℂ) : List EventCode → ℂ → ℂ
  | [] => id
  | e::l => f e ∘ composite f l

def correction (f : EventCode → ℂ → ℂ) (a : EventCode → ℂ → ℝ) : List EventCode → ℂ → ℝ
  | [] => fun _ => 0
  | e::l => fun z => a e (composite f l z)+correction f a l z

/-- The forward order of the inverse charts is exactly the order of
the physical event list. Under their actual conformal and continuity
properties, the replay is one field pullback with summed corrections. -/
theorem replay_pullAdd (k : ℝ) (b : Steps) (f : EventCode → ℂ → ℂ)
    (a : EventCode → ℂ → ℝ) (l : List EventCode)
    (hf : ∀ e∈l, DifferentiableOn ℂ (f e) H ∧ InjOn (f e) H ∧ MapsTo (f e) H H ∧ ContinuousOn (a e) H ∧
      ∀ g : HField, eventField k b (e,g)=pullAdd hWin (f e) (a e) g) :
    DifferentiableOn ℂ (composite f l) H ∧ InjOn (composite f l) H ∧
      MapsTo (composite f l) H H ∧ ContinuousOn (correction f a l) H ∧
      ∀ g : HField, l.foldl (fun h e => eventField k b (e,h)) g =
        pullAdd hWin (composite f l) (correction f a l) g := by
  induction l with
  | nil =>
    refine ⟨differentiableOn_id,injective_id.injOn,mapsTo_id _,continuousOn_const,fun g => ?_⟩
    rw [List.foldl_nil]
    change g=pullAdd hWin id 0 g
    exact ((N4_6.pullAdd_id le_rfl 0 (fun _=>rfl) g).trans (N21_2.restrictField_self g)).symm
  | cons e l ih =>
    obtain ⟨hd,hi,hm,hc,hE⟩ := hf e (by simp)
    obtain ⟨h'd,h'i,h'm,h'c,h'F⟩ := ih (fun e he => hf e (List.mem_cons_of_mem _ he))
    refine ⟨hd.comp h'd h'm,hi.comp h'i h'm,hm.comp h'm,
      (hc.comp h'd.continuousOn h'm).add h'c,fun g => ?_⟩
    rw [List.foldl_cons,h'F,hE]
    exact N4_6FieldCompose.pullAdd_comp hd hi hm hc h'd h'i h'm h'c g

/-- A fixed conformal pullback through the active chart reads only the
original field's restriction to the image of the chart. -/
theorem pullAdd_active_restriction {C : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hC : C ≤ hWin) (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H (points C)) (ha : ContinuousOn a H) (g : HField) :
    pullAdd hWin f a g=pullAdd hWin f a (restrictField C g) := by
  have he := N4_6FieldCompose.pullAdd_comp
    (U:=hWin) (V:=C) (W:=hWin) (f:=id) (g:=f) (a:=fun _=>0) (b:=a)
    differentiableOn_id injective_id.injOn hC continuousOn_const hd hi hm ha g
  rw [N4_6.pullAdd_id hC _ (fun _=>rfl)] at he
  simpa only [Function.id_comp,zero_add] using he.symm

/-- The same active pullback is measurable for the restriction
observation, so an active-only event may refine that observation. -/
theorem measurable_active_restriction {C : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hC : C ≤ hWin) (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H (points C)) (ha : ContinuousOn a H) :
    Measurable[observed (restrictField (U:=hWin) C)] (pullAdd hWin f a : HField → HField) := by
  have he : (pullAdd hWin f a : HField → HField)=
      (pullAdd hWin f a : Fld C → HField) ∘ restrictField C :=
    funext (pullAdd_active_restriction hC hd hi hm ha)
  rw [he]
  obtain ⟨P,_,hP,_,_⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm ha
  have hM : Measurable (pullAdd hWin f a : Fld C → HField) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [hP]
    exact (N25_2.measurable_eval (P φ)).add_const _
  exact hM.comp (comap_measurable _)

end IGBlueprint.Lib.N42_1ReplayLocal

#print axioms IGBlueprint.Lib.N42_1ReplayLocal.replay_pullAdd
#print axioms IGBlueprint.Lib.N42_1ReplayLocal.pullAdd_active_restriction
#print axioms IGBlueprint.Lib.N42_1ReplayLocal.measurable_active_restriction
