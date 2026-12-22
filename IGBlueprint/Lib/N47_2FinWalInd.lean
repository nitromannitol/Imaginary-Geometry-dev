import IGBlueprint.Lib.N47_2FinWalMea
import IGBlueprint.Lib.N47_2FinTipFib

/-!
# Node 47.2, the two walks: the identification

`agree_on`: on an event which fixes the stage of the outward walk the next piece of the first paper agrees with the next
strand. `both`: the induction over the instructions. `two_walks`: **the outward walk of one side is the boundary walk of
the first paper.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE LQGMetric
open InteractingSLE.Exist InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW1WalkExit InteractingSLE.Theorem14.GW1WalkFinish
  InteractingSLE.Theorem14.GW1Bookkeep
open IGBlueprint.Lib.N47_2FinTip (Agree knows_of_inv step_inv ae_eq_fibre)

variable {k : ℝ} {b : Steps} {s : Side} {θ : ℝ} {E : ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞} {o j n : ℕ}

theorem past_sep (n : ℕ) : MeasurableSpace.CountablySeparated (PastData n) := by
  have : StandardBorelSpace (PastData n) := inferInstance
  infer_instance

/-- The program of the first paper. -/
abbrev sp (b : Steps) (s : Side) (θ : ℝ) : ExplSpec := boundaryWalkSpec b.value b.changes θ (dir s)

/-- The hypotheses of the identification. -/
structure Hyp (k : ℝ) (b : Steps) (s : Side) (θ : ℝ) (E : ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞)
    [IsProbabilityMeasure b.law] [StandardBorelSpace HField] : Prop where
  hk : flowing k
  hb : b.valid
  hu : BoundaryPlan.valid [foreverTurn θ s]
  ha : b.permits k [foreverTurn θ s]
  st : IsStagedHistory k b.value b.changes b.law (fun ω : HField => ω) (sp b s θ) E
  rg : ∀ j ω, IsRegularDriver (E j ω)
  dt : ∀ᵐ ω ∂b.law, Data k b s θ fun j => E j ω

variable [IsProbabilityMeasure b.law] [StandardBorelSpace HField]

theorem Hyp.meas (h : Hyp k b s θ E) (m : ℕ) : Measurable (pastMap k b.value b.changes (sp b s θ) E m) :=
  measurable_iff_comap_le.2 (h.st.2.1 m)

theorem Hyp.same (h : Hyp k b s θ E) {m m' : ℕ} (hm : m' ≤ m) {ω ω' : HField}
    (he : pastMap k b.value b.changes (sp b s θ) E m ω = pastMap k b.value b.changes (sp b s θ) E m ω') :
    St1 k b s θ (fun j => E j ω) m' = St1 k b s θ (fun j => E j ω') m' :=
  run_eq_of_pastMap_eq_of_le (fun j _ => h.rg j) he hm

/-- **The next piece on an event which fixes the stage.** -/
theorem agree_on (h : Hyp k b s θ E) (hj : j ≤ J b) {A : Set HField} (hA : NullMeasurableSet A b.law)
    (hH : ∀ᵐ ω ∂b.law, ω ∈ A → Here k b s θ (fun j => E j ω) ω o j n) {Q : HField → Prop}
    (hQ : ∀ᵐ ω ∂b.law, ω ∈ A ↔ Q ω)
    (hs : ∀ ω ω', (∀ m ≤ 2 * j, St1 k b s θ (fun j => E j ω) m = St1 k b s θ (fun j => E j ω') m) → (Q ω ↔ Q ω'))
    {L : Set WordLog} (hL : ∀ᵐ ω ∂b.law, ω ∈ A ↔ (ow k b s θ ω n).log ∈ L) :
    ∀ᵐ ω ∂b.law, ω ∈ A →
      Agree k (E (2 * j) ω) ((ow k b s θ ω n).state.turn k θ) (shift (ow k b s θ ω n).state.h (θ * chi k)) := by
  have hr := h.meas (2 * j)
  have hcs := past_sep (2 * j)
  obtain ⟨A', hA', hAr⟩ := event_of_fibre hr hA hQ fun ω ω' he => hs ω ω' fun m hm => h.same hm he
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all h.hk h.hb h.hu h.ha n
  have hK := knows_of_inv hI hr hA' hAr (ψ := fun l i => dec o (acts l) i) (by
    filter_upwards [hH] with ω a1 a2
    funext i
    exact (a1 a2).ret i i.2) hL
  refine step_inv h.hk hI hr hK (by filter_upwards [hH] with ω a1 a2 using (a1 a2).pos.live) (h.st.1 (2 * j)) ?_
  filter_upwards [h.st.2.2.2 (2 * j), CondKernelAe.ae_ae_condExpKernel
    (m := observed (pastMap k b.value b.changes (sp b s θ) E (2 * j))) hH, hH, ae_eq_fibre (P := b.law) hr measurable_id]
    with ω₀ a1 a2 a3 a4 a5
  obtain ⟨b', J', h', -, c1, c2⟩ := a1 _ _ (Data.launch hj (a3 a5).rdy).2
  refine ⟨b', J', h', ?_, c2⟩
  filter_upwards [a2, a4] with ω d1 d2 d3
  have e1 : St1 k b s θ (fun j => E j ω) (2 * j) = St1 k b s θ (fun j => E j ω₀) (2 * j) := h.same le_rfl d2
  have e2 := (d1 d3).pos.cht
  rw [e1] at e2
  exact e2.transport (c1 ω)

/-- **The two walks at every even instruction.** -/
theorem both (h : Hyp k b s θ E)
    (ho : (o = 0 ∧ ((ow k b s θ 0 0).state.turn k θ).ready) ∨ (o = 1 ∧ ¬ ((ow k b s θ 0 0).state.turn k θ).ready)) :
    ∀ j ≤ J b + 1, ∀ᵐ ω ∂b.law, (∃ n, Here k b s θ (fun j => E j ω) ω o j n) ∨ Over k b s θ (fun j => E j ω) ω o j
  | 0, _ => by
    filter_upwards [ae_path h.hk h.hb h.hu h.ha] with ω h1
    exact Or.inl ⟨0, here_zero h.hb h1 o⟩
  | j + 1, hj => by
    have hj' : j ≤ J b := by omega
    have ih := both h ho j (by omega)
    have hp := ae_path h.hk h.hb h.hu h.ha
    have key : ∀ᵐ ω ∂b.law, ∀ n, Here k b s θ (fun j => E j ω) ω o j n →
        Agree k (E (2 * j) ω) ((ow k b s θ ω n).state.turn k θ) (shift (ow k b s θ ω n).state.h (θ * chi k)) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have h1 := agree_on (o := o) (n := 0) h hj' (A := univ) MeasurableSet.univ.nullMeasurableSet (by
          filter_upwards [hp] with ω a1 _ using here_zero h.hb a1 o) (Q := fun _ => True)
          (ae_of_all _ fun ω => ⟨fun _ => trivial, fun _ => mem_univ _⟩) (fun _ _ _ => Iff.rfl) (L := univ)
          (ae_of_all _ fun ω => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩)
        filter_upwards [h1] with ω a1 n a2
        have a3 : n = 0 := a2.num
        subst a3
        exact a1 (mem_univ _)
      · refine ae_all_iff.2 fun n => ?_
        obtain ⟨L, hL⟩ := log_set h.hk h.hb h.hu h.ha n (j - o)
        have h1 := agree_on (o := o) (n := n) h hj' (active_null h.hk h.hb h.hu h.ha n (j - o)) (by
          filter_upwards [ih] with ω a1 a2 using here_of a1 h0 a2.1 a2.2)
          (Q := fun ω => LaunchReady k b.value θ (dir s) (St1 k b s θ (fun j => E j ω) (2 * j)) ∧
            n = cnt b s (St1 k b s θ fun j => E j ω) j) (by
          filter_upwards [ih] with ω a1
          constructor
          · intro a2
            have a3 := here_of a1 h0 a2.1 a2.2
            exact ⟨a3.rdy, a3.num⟩
          · rintro ⟨a2, a3⟩
            rcases a1 with ⟨n', a4⟩ | a4
            · have a5 : n = n' := a3.trans a4.num.symm
              subst a5
              exact ⟨⟨a4.pos.live, a4.turn h0⟩, a4.len⟩
            · exact absurd a4.1 a2.not_done) (fun ω ω' a1 => by
          show (_ ∧ _) ↔ (_ ∧ _)
          rw [a1 (2 * j) le_rfl, cnt_congr j a1]) hL
        filter_upwards [h1] with ω a1 a2
        exact a1 ⟨⟨a2.pos.live, a2.turn h0⟩, a2.len⟩
    filter_upwards [ih, key, hp, h.dt] with ω a1 a2 a3 a4
    rcases a1 with ⟨n, a5⟩ | ⟨a5, M, c1, c2, c3⟩
    · exact a5.leap h.hk h.hb a4 a3 hj' ho (a2 n a5)
    · right
      have e1 : St1 k b s θ (fun j => E j ω) (2 * j + 1) = St1 k b s θ (fun j => E j ω) (2 * j) := done_run_succ _ _ a5
      have e2 : St1 k b s θ (fun j => E j ω) (2 * j + 1 + 1) = St1 k b s θ (fun j => E j ω) (2 * j + 1) :=
        done_run_succ _ _ (by
          show stStatus (St1 k b s θ (fun j => E j ω) (2 * j + 1)) = stDone
          rw [e1]; exact a5)
      have e3 : St1 k b s θ (fun j => E j ω) (2 * (j + 1)) = St1 k b s θ (fun j => E j ω) (2 * j) := e2.trans e1
      exact ⟨by rw [e3]; exact a5, M, c1, by rw [e3]; exact c2, c3.trans (Nat.sub_le_sub_right (Nat.le_succ j) o)⟩

/-- **The outward walk of one side is the boundary walk of the first paper.** -/
theorem walk_set (h : Hyp k b s θ E) : ∀ᵐ ω ∂b.law,
    (Outward.result k b [foreverTurn θ s] ω).state.past.finiteTrace =
      ExplState.physSet k b.value b.changes (sp b s θ) fun j => E j ω := by
  obtain ⟨o, ho⟩ : ∃ o : ℕ, (o = 0 ∧ ((ow k b s θ 0 0).state.turn k θ).ready) ∨
      (o = 1 ∧ ¬ ((ow k b s θ 0 0).state.turn k θ).ready) := by
    by_cases h1 : ((ow k b s θ 0 0).state.turn k θ).ready
    · exact ⟨0, Or.inl ⟨rfl, h1⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, h1⟩⟩
  filter_upwards [both h ho (J b + 1) le_rfl, h.dt, ae_path h.hk h.hb h.hu h.ha] with ω a1 a2 a3
  have hlen : (sp b s θ).2.2.length = 2 * (J b + 1) := boundaryWalk_length _ _ _ _
  have hd : stStatus (St1 k b s θ (fun j => E j ω) (2 * (J b + 1))) = stDone := by
    rw [← hlen]
    exact walkCompletion_of_forwardExit _ (forwardExit_at_rounds_of_classifiedExits h.hk.1 h.hb _ fun m hm =>
      (a2.stage m hm).2.2.2)
  rcases a1 with ⟨n, a4⟩ | ⟨-, M, c1, c2, -⟩
  · exact absurd hd a4.rdy.not_done
  · have hpl : ∀ i ∈ [foreverTurn θ s], ∀ j ∈ [foreverTurn θ s], |i.θ - j.θ| ≤ π := h.hu.2.2
    have e1 : ow k b s θ ω (max M (bound b [foreverTurn θ s])) = ow k b s θ ω M :=
      atStage_ended (le_max_left _ _) (Or.inl c1)
    have e2 : ow k b s θ ω (max M (bound b [foreverTurn θ s])) = ow k b s θ ω (bound b [foreverTurn θ s]) :=
      atStage_ended (le_max_right _ _) (ended_bound h.hk hpl a3)
    rw [result_eq h.hk hpl a3]
    show (ow k b s θ ω (bound b [foreverTurn θ s])).state.past.finiteTrace = _
    rw [← e2, e1, c2, physSet_eq_statePhysicalSet, hlen]
    rfl

end IGBlueprint.Lib.N47_2Fin.Wal
