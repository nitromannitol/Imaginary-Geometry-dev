import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N42_1FinCut
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N37_3Stage
import IGBlueprint.Inherited

/-!
# Node 42.1: the record of a stage at a stop

`cutStage a s` is the stage retained by the walk at the time `s` (the whole stage if `s = ∞`), and
`core a s` adds the flag "the lifetime has been reached". The version `normS a = decode (code a)` has
continuous paths for every stage and agrees with `a` on good stages; read on it, the record is
measurable (`measurable_core_norm`). Under a signed coupling, the record at a stopping time `S ≤ life`
of the driving filtration knows that filtration strictly before `S` (`knows_core`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3

/-- The stage retained at the time `s`. -/
def cutStage (a : Stage) (s : ℝ≥0∞) : Stage :=
  if s = ⊤ then a else RootData.stopped a s.toNNReal

/-- The retained stage and the flag of the end of life. -/
def core (a : Stage) (s : ℝ≥0∞) : Stage × Bool := (cutStage a s, decide (a.life ≤ s))

theorem cutT_top (t : ℝ≥0) : cutT t ⊤ = t := by simp [cutT]

theorem cutT_coe (t s : ℝ≥0) : cutT t (s : ℝ≥0∞) = min t s := by
  rw [cutT, ← ENNReal.coe_min, ENNReal.toNNReal_coe]

theorem cutT_of_lt {t : ℝ≥0} {s : ℝ≥0∞} (h : (t : ℝ≥0∞) ≤ s) : cutT t s = t := by
  rw [cutT, min_eq_left h, ENNReal.toNNReal_coe]

theorem cutT_of_ge {t : ℝ≥0} {s : ℝ≥0∞} (h : s ≤ t) : cutT t s = s.toNNReal := by
  rw [cutT, min_eq_right h]

theorem cutT_le (t : ℝ≥0) (s : ℝ≥0∞) : (cutT t s : ℝ≥0∞) ≤ s := by
  induction s using ENNReal.recTopCoe with
  | top => exact le_top
  | coe s => rw [cutT_coe]; exact ENNReal.coe_le_coe.2 (min_le_right _ _)

theorem cutT_zero (s : ℝ≥0∞) : cutT 0 s = 0 := by simp [cutT]

theorem continuous_cutT (s : ℝ≥0∞) : Continuous fun t => cutT t s := by
  induction s using ENNReal.recTopCoe with
  | top => simp only [cutT_top]; exact continuous_id
  | coe s => simp only [cutT_coe]; exact continuous_id.min continuous_const

theorem measurable_cutT : Measurable fun p : ℝ≥0 × ℝ≥0∞ => cutT p.1 p.2 :=
  ((measurable_coe_nnreal_ennreal.comp measurable_fst).min measurable_snd).ennreal_toNNReal

theorem cutStage_W (a : Stage) (s : ℝ≥0∞) (t : ℝ≥0) : (cutStage a s).W t = a.W (cutT t s) := by
  induction s using ENNReal.recTopCoe with
  | top => simp [cutStage, cutT_top]
  | coe s =>
    rw [cutT_coe, min_comm]
    simp [cutStage, RootData.stopped, Drive.stopW]

theorem cutStage_V (a : Stage) (s : ℝ≥0∞) (e : Side) (i : ℕ) (t : ℝ≥0) :
    (cutStage a s).V e i t = a.V e i (cutT t s) := by
  induction s using ENNReal.recTopCoe with
  | top => simp [cutStage, cutT_top]
  | coe s =>
    rw [cutT_coe, min_comm]
    simp [cutStage, RootData.stopped]

theorem cutStage_eta (a : Stage) (s : ℝ≥0∞) (t : ℝ≥0) : (cutStage a s).η t = a.η (cutT t s) := by
  induction s using ENNReal.recTopCoe with
  | top => simp [cutStage, cutT_top]
  | coe s =>
    rw [cutT_coe, min_comm]
    simp [cutStage, RootData.stopped]

theorem cutStage_life {a : Stage} {s : ℝ≥0∞} (hs : s ≤ a.life) : (cutStage a s).life = s := by
  induction s using ENNReal.recTopCoe with
  | top => simpa [cutStage] using hs
  | coe s => simp [cutStage, RootData.stopped]

/-! ### Measurability -/

theorem measurable_decide {α : Type*} [MeasurableSpace α] {p : α → Prop} [∀ a, Decidable (p a)]
    (hp : MeasurableSet {a | p a}) : Measurable fun a => decide (p a) := by
  have e : (fun a => decide (p a)) = fun a => if p a then true else false := by
    funext a
    by_cases h : p a <;> simp [h]
  rw [e]
  exact Measurable.ite hp measurable_const measurable_const

/-- All paths of the stage are continuous. -/
def Cont (a : Stage) : Prop := (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧ Continuous a.η

theorem Cont.cutStage {a : Stage} (ha : Cont a) (s : ℝ≥0∞) : Cont (cutStage a s) := by
  refine ⟨⟨?_, fun e i => ?_⟩, ?_⟩
  · have e : (N42_1Fin.cutStage a s).W = a.W ∘ fun t => cutT t s := funext fun t => cutStage_W a s t
    rw [e]; exact ha.1.1.comp (continuous_cutT s)
  · have e' : (N42_1Fin.cutStage a s).V e i = a.V e i ∘ fun t => cutT t s :=
      funext fun t => cutStage_V a s e i t
    rw [e']; exact (ha.1.2 e i).comp (continuous_cutT s)
  · have e : (N42_1Fin.cutStage a s).η = a.η ∘ fun t => cutT t s := funext fun t => cutStage_eta a s t
    rw [e]; exact ha.2.comp (continuous_cutT s)

/-- A family of stages with continuous paths is measurable when its readings are. -/
theorem measurable_stage {α : Type*} [MeasurableSpace α] {G : α → Stage} (hc : ∀ a, Cont (G a))
    (hW : ∀ t, Measurable fun a => (G a).W t) (hV : ∀ s i t, Measurable fun a => (G a).V s i t)
    (hη : ∀ t, Measurable fun a => (G a).η t) (hl : Measurable fun a => (G a).life) :
    Measurable G := by
  have h1 : Measurable fun a => (G a).toDrive := by
    refine StageLaw.measurable_of_comap ?_
    refine (measurable_pi_iff.2 hW).prodMk ((measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 fun t => hV s i t).prodMk (hl.prodMk ?_))
    have e : (fun a => decide (Continuous (G a).toDrive.W ∧ ∀ s i, Continuous ((G a).toDrive.V s i))) =
        fun _ => true := funext fun a => decide_eq_true (hc a).1
    show Measurable fun a => decide (Continuous (G a).toDrive.W ∧ ∀ s i, Continuous ((G a).toDrive.V s i))
    rw [e]; exact measurable_const
  refine StageLaw.measurable_of_comap (h1.prodMk ((measurable_pi_iff.2 hη).prodMk ?_))
  have e : (fun a => decide (Continuous (G a).η)) = fun _ => true :=
    funext fun a => decide_eq_true (hc a).2
  show Measurable fun a => decide (Continuous (G a).η)
  rw [e]; exact measurable_const

theorem measurable_cutStage {α : Type*} [MeasurableSpace α] {G : α → Stage} (hG : Measurable G)
    (hc : ∀ a, Cont (G a)) {s : α → ℝ≥0∞} (hs : Measurable s) (hsl : ∀ a, s a ≤ (G a).life) :
    Measurable fun a => cutStage (G a) (s a) := by
  have hr : ∀ t : ℝ≥0, Measurable fun a => (a, cutT t (s a)) := fun t =>
    measurable_id.prodMk (measurable_cutT.comp (measurable_const.prodMk hs))
  refine measurable_stage (fun a => (hc a).cutStage _) (fun t => ?_) (fun e i t => ?_) (fun t => ?_) ?_
  · simp only [cutStage_W]
    have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) a => (G a).W t) :=
      measurable_uncurry_of_continuous_of_measurable (fun a => (hc a).1.1)
        fun t => (N37_3Stage.measurable_W_at t).comp hG
    exact h1.comp ((hr t).snd.prodMk measurable_id)
  · simp only [cutStage_V]
    have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) a => (G a).V e i t) :=
      measurable_uncurry_of_continuous_of_measurable (fun a => (hc a).1.2 e i)
        fun t => (N37_3Stage.measurable_V_at e i t).comp hG
    exact h1.comp ((hr t).snd.prodMk measurable_id)
  · simp only [cutStage_eta]
    have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) a => (G a).η t) :=
      measurable_uncurry_of_continuous_of_measurable (fun a => (hc a).2)
        fun t => (PathMeasurable.measurable_eta_at t).comp hG
    exact h1.comp ((hr t).snd.prodMk measurable_id)
  · simp only [cutStage_life (hsl _)]
    exact hs

theorem measurable_core {α : Type*} [MeasurableSpace α] {G : α → Stage} (hG : Measurable G)
    (hc : ∀ a, Cont (G a)) {s : α → ℝ≥0∞} (hs : Measurable s) (hsl : ∀ a, s a ≤ (G a).life) :
    Measurable fun a => core (G a) (s a) := by
  refine (measurable_cutStage hG hc hs hsl).prodMk ?_
  exact measurable_decide (measurableSet_le (PathMeasurable.measurable_life.comp hG) hs)

/-- The version of a stage read from its code: its paths are continuous for every stage. -/
def normS (a : Stage) : Stage := decode (code a)

theorem cont_decode (c : StageCode) : Cont (decode c) :=
  ⟨⟨continuous_regC _, fun _ _ => continuous_regC _⟩, StageLaw.continuous_creg _⟩

theorem cont_normS (a : Stage) : Cont (normS a) := cont_decode _

theorem measurable_normS : Measurable normS := measurable_decode.comp measurable_code

theorem normS_life (a : Stage) : (normS a).life = a.life := rfl

theorem normS_eq {a : Stage} (ha : Good a) : normS a = a := decode_code ha

theorem measurable_core_norm {α : Type*} [MeasurableSpace α] {G : α → Stage} (hG : Measurable G)
    {s : α → ℝ≥0∞} (hs : Measurable s) :
    Measurable fun a => core (normS (G a)) (min (s a) (G a).life) :=
  measurable_core (measurable_normS.comp hG) (fun _ => cont_normS _)
    (hs.min (PathMeasurable.measurable_life.comp hG)) fun _ => min_le_right _ _

end IGBlueprint.Lib.N42_1Fin
