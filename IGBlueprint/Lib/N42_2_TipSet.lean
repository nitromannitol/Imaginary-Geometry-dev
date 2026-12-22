import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.N42_1KernelMap
import IGBlueprint.Lib.N25_1RecordMeas

/-! Node 42.2: the event that a tip is reached, read from the recorded data. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## The tip event is read from the recorded data -/

theorem done_false_of_last (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) (n : ℕ) :
    ∀ e, (Outward.atStage k b u h n).log.getLast? = some e → e.naturalEnd = false →
      (Outward.atStage k b u h n).state.done = false := by
  have hpush : ∀ (c : Outward) (d : SwitchState) (i : BoundaryTurn) (a : Option Stage)
      (s : Option Side) (τ L : ℝ≥0∞) e, (c.push d i a s τ L).log.getLast? = some e →
      e.naturalEnd = false → (c.push d i a s τ L).state.done = false := by
    intro c d i a s τ L e he hn
    simp only [Outward.push, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at he ⊢
    subst he
    have hlt : τ < L := by
      by_contra hc
      simp [not_lt.1 hc] at hn
    have ht : min τ L ≠ ⊤ := by
      rw [min_eq_left hlt.le]
      exact (hlt.trans_le le_top).ne
    simpa using ht
  induction n with
  | zero => intro e he; simp [Outward.atStage, Outward.initial] at he
  | succ n ih =>
    have hs : Outward.atStage k b u h (n+1)
        = Outward.step k u (Outward.atStage k b u h n) := by
      simp only [Outward.atStage, Function.iterate_succ_apply']
    rw [hs]
    set c := Outward.atStage k b u h n with hc
    unfold Outward.step
    split_ifs with h1
    · exact ih
    · cases hu : u[c.index]? with
      | none => exact ih
      | some i =>
        dsimp only
        split_ifs
        · exact hpush _ _ _ _ _ _ _
        · exact hpush _ _ _ _ _ _ _

theorem done_false_of_insideTip (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField)
    (hi : (Outward.result k b u h).insideTip) : (Outward.result k b u h).state.done = false := by
  obtain ⟨-, e, he, -, -, hn⟩ := hi
  exact done_false_of_last k b u h _ e he hn

/-- The recorded data which the tip event is read from. -/
def tipSet (α : Type) : Set ((WordLog × ℕ × ℝ × (Curve × Word × Bool × α)) × Word × ℝ) :=
  {y | y.1.2.2.2.1.finish ∈ half ∧ ∃ n : ℕ, y.1.1.length = n+1 ∧
    y.1.1[n]? ∈ some '' {e : WordEvent | 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false}}

theorem measurableSet_tipSet {α : Type} [MeasurableSpace α] : MeasurableSet (tipSet α) := by
  have hcomap : Measurable fun e : WordEvent =>
      (e.θ,e.active,e.direction,e.duration,e.naturalEnd,e.used) := comap_measurable _
  have hdur : Measurable fun e : WordEvent => e.duration :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp hcomap
  have hact : Measurable fun e : WordEvent => e.active :=
    (measurable_fst.comp measurable_snd).comp hcomap
  have hnat : Measurable fun e : WordEvent => e.naturalEnd :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))).comp hcomap
  have hsome : MeasurableSet {o : Option Stage | o.isSome} := by
    have : {o : Option Stage | o.isSome} = {none}ᶜ := by
      ext o; cases o <;> simp
    rw [this]
    exact N25_1.measurableSet_option_none.compl
  have hE : MeasurableSet
      {e : WordEvent | 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false} :=
    (measurableSet_lt measurable_const hdur).inter
      ((hact hsome).inter (hnat (measurableSet_singleton false)))
  have hlog : Measurable fun y : (WordLog × ℕ × ℝ × (Curve × Word × Bool × α)) × Word × ℝ =>
      y.1.1 := measurable_fst.comp measurable_fst
  have hpast : Measurable fun y : (WordLog × ℕ × ℝ × (Curve × Word × Bool × α)) × Word × ℝ =>
      y.1.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_fst)))
  have hfin : MeasurableSet
      {y : (WordLog × ℕ × ℝ × (Curve × Word × Bool × α)) × Word × ℝ |
        y.1.2.2.2.1.finish ∈ half} :=
    (N1_1.measurable_finish.comp hpast)
      (OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H).measurableSet
  refine hfin.inter ?_
  have : MeasurableSet (⋃ n : ℕ,
      {y : (WordLog × ℕ × ℝ × (Curve × Word × Bool × α)) × Word × ℝ | y.1.1.length = n+1} ∩
      {y | y.1.1[n]? ∈ some '' {e : WordEvent |
        0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false}}) := by
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
    · exact ((N42_1ListCode.measurable_length.comp hlog) (measurableSet_singleton (n+1)))
    · exact ((N25_1.measurable_list_getElem? n).comp hlog)
        (N25_1.measurableSet_option_some_image hE)
  refine Eq.subst (motive := fun S => MeasurableSet S) ?_ this
  ext y
  exact mem_iUnion

theorem insideTip_iff_tipSet (c : Outward) :
    c.insideTip ↔ ((Outward.info c, c.state.w, c.state.last) ∈
      tipSet SphereMap) := by
  show _ ↔ c.state.past.finish ∈ half ∧ ∃ n : ℕ, c.log.length = n+1 ∧
    c.log[n]? ∈ some '' {e : WordEvent | 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false}
  unfold Outward.insideTip
  refine and_congr Iff.rfl ?_
  rw [List.getLast?_eq_getElem?]
  constructor
  · rintro ⟨e, he, h1, h2, h3⟩
    have hpos : 0 < c.log.length := by
      rcases Nat.eq_zero_or_pos c.log.length with h0 | h0
      · simp [List.eq_nil_of_length_eq_zero h0] at he
      · exact h0
    exact ⟨c.log.length - 1, by omega, e, ⟨h1, h2, h3⟩, he.symm⟩
  · rintro ⟨n, hn, e, ⟨h1, h2, h3⟩, he⟩
    refine ⟨e, ?_, h1, h2, h3⟩
    rw [hn, Nat.add_sub_cancel]
    exact he.symm

end IGBlueprint.Lib.N42_2
