import IGBlueprint.Lib.N42_1FinCore
import IGBlueprint.Lib.N42_1FinSS2
import IGBlueprint.Lib.N42_1FinMList
import IGBlueprint.Outward

/-!
# Node 42.1: a standard Borel code of the records

`RC` is a standard Borel space, `encR` and `decR` are measurable, and `decR (encR r) = r` for records with
continuous paths. `lastE` reads the code of the last record from the last event of a log.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N30_2Rec
open InteractingSLE.Sec2.Assembly hiding PCode

abbrev RC : Type := (StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode) × Bool

theorem borel_RC : StandardBorelSpace RC := by
  have := standardBorelSpace_stageCode
  have : StandardBorelSpace InteractingSLE.Sec2.Assembly.PCode := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode) := StandardBorelSpace.prod
  have : StandardBorelSpace (StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

def encR (r : Stage × Bool) : RC :=
  ((code r.1, enc fun t => (r.1.η t).re, enc fun t => (r.1.η t).im), r.2)

def decS (c : StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode) : Stage :=
  { toDrive := decodeDrive c.1, η := fun t => ⟨regC c.2.1 t, regC c.2.2 t⟩ }

def decR (c : RC) : Stage × Bool := (decS c.1, c.2)

theorem measurable_encR : Measurable encR := by
  have h1 : ∀ t, Measurable fun r : Stage × Bool => r.1.η t := fun t =>
    (PathMeasurable.measurable_eta_at t).comp measurable_fst
  exact (((measurable_code.comp measurable_fst).prodMk
    ((measurable_enc_comp fun t => Complex.measurable_re.comp (h1 t)).prodMk
      (measurable_enc_comp fun t => Complex.measurable_im.comp (h1 t)))).prodMk measurable_snd)

theorem decS_cont (c : StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode) : Cont (decS c) :=
  ⟨⟨continuous_regC _, fun _ _ => continuous_regC _⟩,
    Complex.continuous_ofReal.comp (continuous_regC c.2.1) |>.add
      ((Complex.continuous_ofReal.comp (continuous_regC c.2.2)).mul continuous_const) |>.congr
      fun _ => (Complex.mk_eq_add_mul_I _ _).symm⟩

theorem measurable_decR : Measurable decR := by
  have h1 : Measurable decS := by
    have hd : Measurable fun c : StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode => decodeDrive c.1 :=
      measurable_decodeDrive.comp measurable_fst
    refine measurable_stage decS_cont (fun t => ?_) (fun s i t => ?_) (fun t => ?_) ?_
    · exact (measurable_pi_apply t).comp (measurable_decodeDrive_W.comp measurable_fst)
    · have h2 : Measurable fun c : StageCode => regC (sideC c s i) t :=
        (measurable_pi_apply t).comp (measurable_regC.comp (measurable_sideC s i))
      exact h2.comp measurable_fst
    · have h2 : Measurable fun c : StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode => regC c.2.1 t :=
        (measurable_pi_apply t).comp (measurable_regC.comp (measurable_fst.comp measurable_snd))
      have h3 : Measurable fun c : StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode => regC c.2.2 t :=
        (measurable_pi_apply t).comp (measurable_regC.comp (measurable_snd.comp measurable_snd))
      exact Complex.measurableEquivRealProd.symm.measurable.comp (h2.prodMk h3)
    · exact measurable_fst.comp measurable_fst
  exact (h1.comp measurable_fst).prodMk measurable_snd

theorem decR_encR {r : Stage × Bool} (hr : Cont r.1) : decR (encR r) = r := by
  refine Prod.ext (stage_ext (decodeDrive_code hr.1) ?_) rfl
  funext t
  have h1 : regC (enc fun t => (r.1.η t).re) = fun t => (r.1.η t).re :=
    regC_enc (Complex.continuous_re.comp hr.2)
  have h2 : regC (enc fun t => (r.1.η t).im) = fun t => (r.1.η t).im :=
    regC_enc (Complex.continuous_im.comp hr.2)
  show (⟨regC (enc fun t => (r.1.η t).re) t, regC (enc fun t => (r.1.η t).im) t⟩ : ℂ) = _
  rw [h1, h2]

/-! ### Reading the last event -/

theorem measurable_getDO {α : Type} [MeasurableSpace α] (d : α) : Measurable fun o : Option α => o.getD d := by
  intro A hA
  have h1 : MeasurableSet (some '' A : Set (Option α)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)
  have h2 : MeasurableSet ({none} : Set (Option α)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  by_cases hd : d ∈ A
  · have e : (fun o : Option α => o.getD d) ⁻¹' A = {none} ∪ some '' A := by
      ext o
      cases o <;> simp [hd]
    rw [e]
    exact h2.union h1
  · have e : (fun o : Option α => o.getD d) ⁻¹' A = some '' A := by
      ext o
      cases o <;> simp [hd]
    rw [e]
    exact h1

/-- The record behind an event: a walk step has the empty record. -/
def evR (e : WordEvent) : Stage × Bool :=
  if e.direction = none then (e.active.getD zeroStage, e.naturalEnd) else (zeroStage, false)

theorem measurable_evR : Measurable evR := by
  have h0 : Measurable fun e : WordEvent => (e.θ, e.active, e.direction, e.duration, e.naturalEnd, e.used) :=
    comap_measurable _
  have h1 : Measurable fun e : WordEvent => e.active := measurable_fst.comp (measurable_snd.comp h0)
  have h2 : Measurable fun e : WordEvent => e.direction :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h0))
  have h3 : Measurable fun e : WordEvent => e.naturalEnd := measurable_fst.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h0))))
  have h4 : MeasurableSet {e : WordEvent | e.direction = none} :=
    h2 (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  exact Measurable.ite h4 (((measurable_getDO zeroStage).comp h1).prodMk h3) measurable_const

instance : Inhabited WordEvent := ⟨⟨0, none, none, 0, false, false⟩⟩

/-- The observation of the records from the log, step by step. -/
def readLog {C : Type} (γ : WordLog → C) (n : ℕ) (l : WordLog) : C × RC :=
  if l.length = n + 1 then (γ (l.take n), encR (evR (entry l n))) else (γ l, encR (zeroStage, false))

theorem measurable_readLog {C : Type} [MeasurableSpace C] {γ : WordLog → C} (hγ : Measurable γ) (n : ℕ) :
    Measurable (readLog γ n) := by
  refine Measurable.ite ?_ ?_ ?_
  · exact measurable_length (measurableSet_singleton (n + 1))
  · exact (hγ.comp (measurable_take measurable_id n)).prodMk
      (measurable_encR.comp (measurable_evR.comp (measurable_getD measurable_id n)))
  · exact hγ.prodMk measurable_const

theorem readLog_snoc {C : Type} (γ : WordLog → C) {n : ℕ} {l : WordLog} (h : l.length = n) (e : WordEvent) :
    readLog γ n (l ++ [e]) = (γ l, encR (evR e)) := by
  unfold readLog
  rw [ite_eq_left (by simp [h])]
  refine Prod.ext ?_ ?_
  · show γ ((l ++ [e]).take n) = γ l
    rw [← h, List.take_left]
  · show encR (evR (entry (l ++ [e]) n)) = encR (evR e)
    congr 2
    unfold entry
    rw [← h, List.getElem?_append_right le_rfl]
    simp

theorem readLog_same {C : Type} (γ : WordLog → C) {n : ℕ} {l : WordLog} (h : l.length ≤ n) :
    readLog γ n l = (γ l, encR (zeroStage, false)) := by
  unfold readLog
  rw [ite_eq_right (by omega)]

end IGBlueprint.Lib.N42_1Fin
