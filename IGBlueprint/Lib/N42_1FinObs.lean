import IGBlueprint.Lib.N42_1FinMOStep
import IGBlueprint.Lib.N42_1FinCode

/-!
# Node 42.1: the record of a step

`recO k u c`: the record of the step of the state `c`. It is read from the last event of the log
(`log_step`), it is measurable for a fixed state (`measurable_record`) and for a random state (`aem_recO`),
and the event that the launched strand is good is measurable (`aem_launch`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {S : Skel} {i : BoundaryTurn}

/-- The record of the step of a state. -/
def recO (k : ℝ) (u : BoundaryPlan) (c : Outward) : Stage × Bool :=
  if c.ended u then (zeroStage, false) else
    match u[c.index]? with
    | none => (zeroStage, false)
    | some i => if (c.state.turn k i.θ).ready then recT (i.test c.log) (c.state.strand k i.θ)
      else (zeroStage, false)

theorem recO_ended {c : Outward} (h : c.ended u) : recO k u c = (zeroStage, false) := ite_eq_left h

theorem recO_run {c : Outward} (h : ¬ c.ended u) (hi : u[c.index]? = some i)
    (hr : (c.state.turn k i.θ).ready) : recO k u c = recT (i.test c.log) (c.state.strand k i.θ) := by
  unfold recO
  rw [ite_eq_right h, hi]
  exact ite_eq_left hr

theorem recO_walk {c : Outward} (h : ¬ c.ended u) (hi : u[c.index]? = some i)
    (hr : ¬ (c.state.turn k i.θ).ready) : recO k u c = (zeroStage, false) := by
  unfold recO
  rw [ite_eq_right h, hi]
  exact ite_eq_right hr

theorem record_eq (h : HField) : record k u S h = recO k u (S.out h) := by
  by_cases he : (S.out h).ended u
  · rw [recO_ended he]
    exact ite_eq_left he
  · obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    have hidx' : u[S.idx]? = some i := hidx
    have he' : ¬ (S.done = true ∨ u.length ≤ S.idx) := he
    by_cases hr : ((S.out h).state.turn k i.θ).ready
    · rw [recO_run he hidx hr]
      unfold record
      rw [ite_eq_right he', hidx']
      exact ite_eq_left hr
    · rw [recO_walk he hidx hr]
      unfold record
      rw [ite_eq_right he', hidx']
      exact ite_eq_right hr

theorem Same.recO {c c' : Outward} (e : Same c c') : recO k u c = recO k u c' := by
  have hee : c.ended u ↔ c'.ended u := by
    unfold Outward.ended
    rw [e.done, e.idx]
  by_cases he : c.ended u
  · rw [recO_ended he, recO_ended (hee.1 he)]
  · obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    have he' := fun h => he (hee.2 h)
    have hidx' : u[c'.index]? = some i := by rw [← e.idx]; exact hidx
    by_cases hr : (c.state.turn k i.θ).ready
    · rw [recO_run he hidx hr, recO_run he' hidx' (by rw [← e.turn]; exact hr), e.log, e.strand hd]
    · rw [recO_walk he hidx hr, recO_walk he' hidx' (by rw [← e.turn]; exact hr)]

theorem cont_zeroStage : Cont zeroStage := ⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩

theorem cont_recO (c : Outward) : Cont (recO k u c).1 := by
  by_cases he : c.ended u
  · rw [recO_ended he]
    exact cont_zeroStage
  · obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    by_cases hr : (c.state.turn k i.θ).ready
    · rw [recO_run he hidx hr]
      exact (cont_normS _).cutStage _
    · rw [recO_walk he hidx hr]
      exact cont_zeroStage

/-- **The log knows the record of the step.** -/
theorem log_step {c : Outward} (hl : Launch k u c) (he : ¬ c.ended u) :
    ∃ e, (c.step k u).log = c.log ++ [e] ∧ evR e = recO k u c := by
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hidx hr, recO_run he hidx hr.2]
    have hg := (hl i hidx hr).ok
    rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      refine ⟨_, rfl, ?_⟩
      rw [recT_good hg]
      exact ite_eq_left rfl
    · rw [flow_top ht]
      refine ⟨_, rfl, ?_⟩
      rw [recT_good hg]
      exact ite_eq_left rfl
  · have hr' : ¬ (c.state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
    rw [step_walk he hidx hr, recO_walk he hidx hr']
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      exact ⟨_, rfl, ite_eq_right (by simp)⟩
    · rw [walk_top ht]
      exact ⟨_, rfl, ite_eq_right (by simp)⟩

/-! ### Measurability for a fixed state -/

theorem measurable_record (hS : SSt k b u S) (hT : ∀ i ∈ u, OwnT (i.test S.log)) :
    Measurable (record k u S) := by
  by_cases he : S.done = true ∨ u.length ≤ S.idx
  · have h1 : record k u S = fun _ => (zeroStage, false) := funext fun h => ite_eq_left he
    rw [h1]
    exact measurable_const
  · obtain ⟨hd, i, hi, hidx⟩ := exists_turn (c := S.out 0) he
    have hd' : S.done = false := hd
    have hidx' : u[S.idx]? = some i := hidx
    by_cases hr : (S.turn k i).ready
    · have h1 : record k u S = recT (i.test S.log) ∘ S.strand k i := by
        funext g
        unfold record
        rw [ite_eq_right he, hidx']
        exact ite_eq_left hr
      rw [h1]
      exact (measurable_recT (hT i hi).meas).comp (hS.meas_strand hd' i)
    · have h1 : record k u S = fun _ => (zeroStage, false) := by
        funext g
        unfold record
        rw [ite_eq_right he, hidx']
        exact ite_eq_right hr
      rw [h1]
      exact measurable_const

/-! ### Measurability for a random state -/

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward}

/-- A statement on the turn of a random state, by cases. -/
theorem aem_turns {β : Type} [MeasurableSpace β] (h : MO c Q) {f : Ω → β} {x : β}
    (h0 : ∀ᵐ ω ∂Q, ((c ω).ended u ∨ ∀ i, u[(c ω).index]? = some i → ¬ ((c ω).state.turn k i.θ).ready) → f ω = x)
    (h1 : ∀ i ∈ u, ∀ Q' : Measure Ω, Q' ≤ Q → (∀ᵐ ω ∂Q', (c ω).state.done = false ∧ ¬ (c ω).ended u ∧
      u[(c ω).index]? = some i ∧ ((c ω).state.turn k i.θ).ready) → AEMeasurable f Q') : AEMeasurable f Q := by
  refine aem_cases (fun ω => ((c ω).state.done, (c ω).index)) fun j => ?_
  have hj := ae_case (h.done.prodMk h.idx) j
  set Q₁ := Q.restrict {ω | ((c ω).state.done, (c ω).index) = j}
  have hac : Q₁ ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have h₁ := h.mono hac
  by_cases he : j.1 = true ∨ u.length ≤ j.2
  · refine (aemeasurable_const (b := x)).congr ?_
    filter_upwards [hj, hac.ae_le h0] with ω h2 h3
    subst h2
    exact (h3 (Or.inl he)).symm
  push Not at he
  obtain ⟨hd, hlt⟩ := he
  have hd' : j.1 = false := by simpa using hd
  set i := u[j.2] with hi
  have hj' : ∀ᵐ ω ∂Q₁, (c ω).state.done = false ∧ ¬ (c ω).ended u ∧ u[(c ω).index]? = some i := by
    filter_upwards [hj] with ω h2
    have h3 : (c ω).state.done = false := (congrArg Prod.fst h2).trans hd'
    have h4 : (c ω).index = j.2 := congrArg Prod.snd h2
    refine ⟨h3, fun h5 => ?_, by rw [h4]; exact List.getElem?_eq_getElem hlt⟩
    rcases h5 with h5 | h5
    · rw [h3] at h5
      exact Bool.false_ne_true h5
    · rw [h4] at h5
      exact absurd h5 (not_le.2 hlt)
  refine aem_cases (fun ω => decide ((c ω).state.turn k i.θ).ready) fun r => ?_
  have hr := ae_case (aem_ready (k := k) h₁ i) r
  have hac₂ : Q₁.restrict {ω | decide ((c ω).state.turn k i.θ).ready = r} ≪ Q₁ :=
    Measure.restrict_le_self.absolutelyContinuous
  cases r with
  | true =>
    refine h1 i (List.getElem_mem hlt) _ (Measure.restrict_le_self.trans Measure.restrict_le_self) ?_
    filter_upwards [hr, hac₂.ae_le hj'] with ω h3 h4
    exact ⟨h4.1, h4.2.1, h4.2.2, of_decide_eq_true h3⟩
  | false =>
    refine (aemeasurable_const (b := x)).congr ?_
    filter_upwards [hr, hac₂.ae_le hj', (hac₂.trans hac).ae_le h0] with ω h3 h4 h5
    refine (h5 (Or.inr fun i' hi' => ?_)).symm
    rw [h4.2.2] at hi'
    obtain rfl := Option.some_injective _ hi'
    exact of_decide_eq_false h3

theorem aem_recO (hu : ∀ i ∈ u, i.valid) (h : MO c Q) : AEMeasurable (fun ω => recO k u (c ω)) Q := by
  refine aem_turns (k := k) (u := u) (x := (zeroStage, false)) h (Eventually.of_forall fun ω h1 => ?_)
    fun i hi Q' hQ h1 => ?_
  · by_cases he : (c ω).ended u
    · exact recO_ended he
    · obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
      exact recO_walk he hidx ((h1.resolve_left he) i hidx)
  · have h2 := h.mono hQ.absolutelyContinuous
    refine (aem_rec (hu i hi) h2.log (aem_strand (k := k) h2 (h1.mono fun ω h => h.1) i)).congr ?_
    filter_upwards [h1] with ω h3
    exact (recO_run h3.2.1 h3.2.2.1 h3.2.2.2).symm

theorem aem_decide {p : Ω → Prop} (h : NullMeasurableSet {ω | p ω} Q) : AEMeasurable (fun ω => decide (p ω)) Q := by
  obtain ⟨t, -, ht, he⟩ := h.exists_measurable_superset_ae_eq
  refine ⟨fun ω => decide (ω ∈ t), measurable_decide ht, ?_⟩
  filter_upwards [he.mem_iff] with ω h1
  exact decide_eq_decide.2 h1.symm

/-- **The event of a good launch is null-measurable.** -/
theorem null_launch [StandardBorelSpace Ω] [IsFiniteMeasure Q] (h : MO c Q) (hs : ∀ᵐ ω ∂Q, St k b u (c ω)) :
    NullMeasurableSet {ω | Launch k u (c ω)} Q := by
  have key : AEMeasurable (fun ω => decide (Launch k u (c ω))) Q := by
    refine aem_turns (k := k) (u := u) (x := true) h (Eventually.of_forall fun ω h1 => ?_)
      fun i hi Q' hQ h1 => ?_
    · refine decide_eq_true fun i hidx hr => ?_
      rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · rw [hr.1] at h1
          exact absurd h1 Bool.false_ne_true
        · rw [List.getElem?_eq_none h1] at hidx
          exact absurd hidx (by simp)
      · exact absurd hr.2 (h1 i hidx)
    · have h2 := h.mono hQ.absolutelyContinuous
      have ha := aem_strand (k := k) h2 (h1.mono fun ω h => h.1) i
      have hv := aem_turn (k := k) h2 i
      have : IsFiniteMeasure Q' := isFiniteMeasure_of_le Q hQ
      refine (aem_decide (nullMeasurableSet_good Q' k hv.measurable_mk ha.measurable_mk)).congr ?_
      filter_upwards [h1, hQ.absolutelyContinuous.ae_le hs, ha.ae_eq_mk, hv.ae_eq_mk] with ω h3 h4 h5 h6
      refine decide_eq_decide.2 ?_
      rw [← h5, ← h6]
      constructor
      · rintro ⟨-, h7⟩ j hj hr
        rw [h3.2.2.1] at hj
        obtain rfl := Option.some_injective _ hj
        exact h7
      · intro h7
        exact ⟨turnW_ordered (h4.live h3.1).1.ord _, h7 i h3.2.2.1 ⟨h3.1, h3.2.2.2⟩⟩
  have h1 := key.nullMeasurableSet_preimage (measurableSet_singleton true)
  have h2 : (fun ω => decide (Launch k u (c ω))) ⁻¹' {true} = {ω | Launch k u (c ω)} := by
    ext ω
    simp
  rwa [h2] at h1

end IGBlueprint.Lib.N42_1Fin
