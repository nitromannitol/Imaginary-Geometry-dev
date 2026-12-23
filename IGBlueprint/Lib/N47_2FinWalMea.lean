import IGBlueprint.Lib.N47_2FinWalLep
import IGBlueprint.Lib.N47_2FinTipInv
import IGBlueprint.Lib.AeFactor

/-!
# Node 47.2, the two walks: which stage of the outward walk belongs to an instruction

`acts_len`: the number of pieces is the number of ready stages before. `here_of`: a ready stage with the right number
of pieces is the stage of the instruction. `log_set`, `active_null`: this event is read from the log and is measurable.
`event_of_fibre`: an event which only depends on `r` is an event of `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE
open InteractingSLE.Exist InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW1WalkExit InteractingSLE.Theorem14.GW1WalkFinish

variable {k : ℝ} {b : Steps} {s : Side} {θ : ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} {h : HField} {o j n m : ℕ}

/-- The stage `n` launches a piece. -/
def act (k : ℝ) (b : Steps) (s : Side) (θ : ℝ) (n : ℕ) (h : HField) : Prop :=
  (ow k b s θ h n).state.done = false ∧ ((ow k b s θ h n).state.turn k θ).ready

theorem step_facts {c : Outward} (h0 : c.index = 0) (h1 : c.state.done = false) :
    ((c.step k [foreverTurn θ s]).state.done = true ∨ (c.step k [foreverTurn θ s]).index = 0) ∧
      (acts (c.step k [foreverTurn θ s]).log).length =
        (acts c.log).length + if (c.state.turn k θ).ready then 1 else 0 := by
  have he : ¬ c.ended [foreverTurn θ s] := by
    rintro (h2 | h2)
    · rw [h1] at h2; exact Bool.noConfusion h2
    · rw [h0] at h2; exact absurd h2 (by simp)
  have hidx : [foreverTurn θ s][c.index]? = some (foreverTurn θ s) := by rw [h0]; rfl
  by_cases hr : (c.state.turn k θ).ready
  · rw [step_flow he hidx ⟨h1, hr⟩, ite_eq_left hr]
    rcases lt_or_eq_of_le (le_top : ftime c k (foreverTurn θ s) ≤ ⊤) with ht | ht
    · rw [N42_1Fin.flow_fin ht]
      refine ⟨Or.inr ?_, ?_⟩
      · show (if _ then _ else _) = 0
        rw [ite_eq_right]
        · exact h0
        · intro h2
          have h3 : (⊤ : ℝ≥0∞) ≤ (c.state.strand k θ).life := h2
          rw [ftime_forever, top_le_iff.1 h3] at ht
          exact lt_irrefl _ ht
      · rw [acts_some _ rfl, List.length_append]; rfl
    · rw [N42_1Fin.flow_top ht]
      exact ⟨Or.inl rfl, by rw [acts_some _ rfl, List.length_append]; rfl⟩
  · rw [step_walk he hidx fun h2 => hr h2.2, ite_eq_right hr]
    rcases lt_or_eq_of_le (le_top : wtime c k (foreverTurn θ s) ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      refine ⟨Or.inr ?_, by rw [acts_none _ rfl]; rfl⟩
      show (if _ then _ else _) = 0
      rw [ite_eq_right]
      · exact h0
      · intro h2
        have h3 : (⊤ : ℝ≥0∞) ≤ Outward.lengthToVertex (c.state.turn k θ) (wside c k (foreverTurn θ s)) := h2
        have h4 : wtime c k (foreverTurn θ s) = ⊤ := by
          unfold wtime
          rw [show Outward.lengthToVertex (c.state.turn k (foreverTurn θ s).θ) (wside c k (foreverTurn θ s)) = ⊤ from
            top_le_iff.1 h3, min_top_right]
          rfl
        rw [h4] at ht
        exact lt_irrefl _ ht
    · rw [walk_top ht]
      exact ⟨Or.inl rfl, by rw [acts_none _ rfl]; rfl⟩

theorem ow_idx : ∀ n, (ow k b s θ h n).state.done = true ∨ (ow k b s θ h n).index = 0
  | 0 => Or.inr rfl
  | n + 1 => by
    rw [ow_succ]
    cases h1 : (ow k b s θ h n).state.done with
    | true => rw [step_ended (Or.inl h1)]; exact Or.inl h1
    | false => exact (step_facts ((ow_idx n).resolve_left (by rw [h1]; simp)) h1).1

theorem acts_succ (n : ℕ) : (acts (ow k b s θ h (n + 1)).log).length =
    (acts (ow k b s θ h n).log).length + if act k b s θ n h then 1 else 0 := by
  rw [ow_succ]
  cases h1 : (ow k b s θ h n).state.done with
  | true =>
    rw [step_ended (Or.inl h1), ite_eq_right fun h2 : act k b s θ n h => ?_, add_zero]
    have := h2.1
    rw [h1] at this
    exact Bool.noConfusion this
  | false =>
    rw [(step_facts ((ow_idx n).resolve_left (by rw [h1]; simp)) h1).2]
    congr 1
    exact if_congr ⟨fun h2 => ⟨h1, h2⟩, fun h2 => h2.2⟩ rfl rfl

theorem acts_mono {m n : ℕ} (hmn : m ≤ n) : (acts (ow k b s θ h m).log).length ≤ (acts (ow k b s θ h n).log).length := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [acts_succ]; exact ih.trans (Nat.le_add_right _ _)

theorem acts_len (n : ℕ) : (acts (ow k b s θ h n).log).length = ∑ m ∈ Finset.range n, if act k b s θ m h then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [acts_succ, ih, Finset.sum_range_succ]

/-- **The stage of an instruction.** -/
theorem here_of (hR : (∃ n, Here k b s θ D h o j n) ∨ Over k b s θ D h o j) (hj : 0 < j) (h1 : act k b s θ n h)
    (h2 : (acts (ow k b s θ h n).log).length = j - o) : Here k b s θ D h o j n := by
  have h3 : (acts (ow k b s θ h (n + 1)).log).length = j - o + 1 := by rw [acts_succ, h2, ite_eq_left h1]
  rcases hR with ⟨n', hH⟩ | ⟨-, M, c1, -, c3⟩
  · have h1' : act k b s θ n' h := ⟨hH.pos.live, hH.turn hj⟩
    have h3' : (acts (ow k b s θ h (n' + 1)).log).length = j - o + 1 := by rw [acts_succ, hH.len, ite_eq_left h1']
    rcases lt_trichotomy n n' with h4 | h4 | h4
    · have h5 := acts_mono (k := k) (b := b) (s := s) (θ := θ) (h := h) (Nat.succ_le_of_lt h4)
      rw [Nat.succ_eq_add_one, h3, hH.len] at h5
      omega
    · rw [h4]; exact hH
    · have h5 := acts_mono (k := k) (b := b) (s := s) (θ := θ) (h := h) (Nat.succ_le_of_lt h4)
      rw [Nat.succ_eq_add_one, h3', h2] at h5
      omega
  · exfalso
    rcases le_or_gt M n with h4 | h4
    · have h5 : ow k b s θ h n = ow k b s θ h M := atStage_ended h4 (Or.inl c1)
      have h6 := h1.1
      rw [h5, c1] at h6
      exact Bool.noConfusion h6
    · have h5 := acts_mono (k := k) (b := b) (s := s) (θ := θ) (h := h) (Nat.succ_le_of_lt h4)
      rw [Nat.succ_eq_add_one, h3] at h5
      omega

theorem cnt_congr {S S' : ℕ → ExplState} : ∀ j, (∀ m ≤ 2 * j, S m = S' m) → cnt b s S j = cnt b s S' j
  | 0, _ => rfl
  | j + 1, h => by
    show cnt b s S j + _ + _ = cnt b s S' j + _ + _
    rw [cnt_congr j fun m hm => h m (by omega), h (2 * j + 1) (by omega), h (2 * (j + 1)) (by omega)]

/-! ### Measurability -/

variable {u : BoundaryPlan}

theorem act_null (hk : flowing k) (hb : b.valid) (hu : BoundaryPlan.valid [foreverTurn θ s])
    (ha : b.permits k [foreverTurn θ s]) (n : ℕ) : NullMeasurableSet {ω | act k b s θ n ω} b.law := by
  have := prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb hu ha n
  exact (inv_live hI).inter ((aem_turn (k := k) hI.mo (foreverTurn θ s)).nullMeasurableSet_preimage
    (measurableSet_ready measurable_id))

/-- The event that the stage `n` launches the piece number `m`. -/
theorem active_null (hk : flowing k) (hb : b.valid) (hu : BoundaryPlan.valid [foreverTurn θ s])
    (ha : b.permits k [foreverTurn θ s]) (n m : ℕ) :
    NullMeasurableSet {ω | act k b s θ n ω ∧ (acts (ow k b s θ ω n).log).length = m} b.law := by
  refine (act_null hk hb hu ha n).inter ?_
  have h1 : AEMeasurable (fun ω : HField => ∑ i ∈ Finset.range n, if act k b s θ i ω then (1 : ℕ) else 0) b.law := by
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    have h2 := (aemeasurable_const (b := (1 : ℕ)) (μ := b.law)).indicator₀ (act_null hk hb hu ha i)
    exact h2
  simp only [acts_len]
  exact h1.nullMeasurableSet_preimage (measurableSet_singleton m)

/-- This event is read from the log. -/
theorem log_set (hk : flowing k) (hb : b.valid) (hu : BoundaryPlan.valid [foreverTurn θ s])
    (ha : b.permits k [foreverTurn θ s]) (n m : ℕ) : ∃ L : Set WordLog, ∀ᵐ ω ∂b.law,
      (act k b s θ n ω ∧ (acts (ow k b s θ ω n).log).length = m) ↔ (ow k b s θ ω n).log ∈ L := by
  have := prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb hu ha n
  refine ⟨{l | ((Φ (γ l)).done = false ∧ (turnW k (Φ (γ l)).w (θ - (Φ (γ l)).l)).ready) ∧ (acts l).length = m}, ?_⟩
  filter_upwards [hI.same, hI.read] with ω h1 h2
  have h3 : (ow k b s θ ω n).state.done = (Φ (γ (ow k b s θ ω n).log)).done := by
    have h4 := h1.done
    rw [h2] at h4
    exact h4
  have h5 : (ow k b s θ ω n).state.turn k θ =
      turnW k (Φ (γ (ow k b s θ ω n).log)).w (θ - (Φ (γ (ow k b s θ ω n).log)).l) := by
    have h6 := h1.w
    have h7 := h1.l
    rw [h2] at h6 h7
    rw [turn_eq]
    exact congrArg₂ (fun v x => turnW k v (θ - x)) h6 h7
  unfold act
  rw [h3, h5]

/-- **An event which only depends on `r`.** -/
theorem event_of_fibre {Ω C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
    [StandardBorelSpace C] {P : Measure Ω} [IsFiniteMeasure P] {r : Ω → C} (hr : Measurable r) {A : Set Ω}
    (hA : NullMeasurableSet A P) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, ω ∈ A ↔ Q ω)
    (hs : ∀ ω ω', r ω = r ω' → (Q ω ↔ Q ω')) : ∃ A', MeasurableSet A' ∧ A =ᵐ[P] r ⁻¹' A' := by
  obtain ⟨B, -, hB, hBA⟩ := hA.exists_measurable_superset_ae_eq
  have hφ : Measurable fun ω => decide (ω ∈ B) := measurable_to_bool (by
    convert hB using 1
    ext ω
    simp)
  obtain ⟨g, hg, -, h1⟩ := AeFactor.ae_factor (P := P) hr hφ (ψ := fun x => decide (∃ ω', r ω' = x ∧ Q ω')) (by
    filter_upwards [hQ, hBA.mem_iff] with ω a1 a2
    refine decide_eq_decide.2 (a2.trans (a1.trans ⟨fun a3 => ⟨ω, rfl, a3⟩, ?_⟩))
    rintro ⟨ω', a3, a4⟩
    exact (hs ω' ω a3).1 a4)
  refine ⟨g ⁻¹' {true}, hg (measurableSet_singleton _), ?_⟩
  filter_upwards [h1, hBA.mem_iff] with ω a1 a2
  refine propext (a2.symm.trans ?_)
  show ω ∈ B ↔ g (r ω) = true
  rw [← a1, decide_eq_true_iff]

end IGBlueprint.Lib.N47_2Fin.Wal
