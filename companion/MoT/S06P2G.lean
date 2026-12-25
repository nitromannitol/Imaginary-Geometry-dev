import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S06P2E
import MoT.S06P2Def

/-!
# P2, part G: stopping times of `𝒢⁺` from events at rational times; the events of an exploration
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0}
  {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-! ## The filtration `𝒢⁺` -/

instance : (plus P 𝒢).IsRightContinuous := inferInstanceAs (withNull P 𝒢).rightCont.IsRightContinuous

theorem withNull_le (t : ℝ≥0) : withNull P 𝒢 t ≤ plus P 𝒢 t := (withNull P 𝒢).le_rightCont t

theorem le_plus (t : ℝ≥0) : 𝒢 t ≤ plus P 𝒢 t := le_trans (le_sup_left : 𝒢 t ≤ withNull P 𝒢 t) (withNull_le t)

theorem null_plus {N : Set Ω} (h : MeasurableSet N) (h0 : P N = 0) (t : ℝ≥0) : MeasurableSet[plus P 𝒢 t] N :=
  withNull_le t _ ((le_sup_right : _ ≤ withNull P 𝒢 t) _ (MeasurableSpace.measurableSet_generateFrom ⟨h, h0⟩))

theorem stop_plus {τ : Ω → WithTop ℝ≥0} (h : IsStoppingTime 𝒢 τ) : IsStoppingTime (plus P 𝒢) τ := fun t => le_plus t _ (h t)

theorem lt_block' (E : Exploration γ w P 𝒢 D S H pos) {τ : Ω → WithTop ℝ≥0} (h : IsStoppingTime (plus P 𝒢) τ) (j : ℕ) :
    MeasurableSet[h.measurableSpace] {ω | τ ω < S j ω} := by
  have h1 := IsStoppingTime.measurableSet_stopping_time_le (stop_plus (P := P) (E.stop j)) h
  have e : {ω | τ ω < S j ω} = {ω | (S j ω : WithTop ℝ≥0) ≤ τ ω}ᶜ := by ext ω; exact (not_le (α := WithTop ℝ≥0)).symm
  rw [e]; exact h1.compl

/-! ## Stopping times from events at rational times -/

theorem le_of_lt_imp {a b : WithTop ℝ≥0} (h : ∀ t : ℝ≥0, a < t → b < t) : b ≤ a := by
  by_contra hn
  rw [not_le] at hn
  lift a to ℝ≥0 using hn.ne_top
  by_cases hb : b = ⊤
  · have := h (a + 1) (WithTop.coe_lt_coe.2 (lt_add_one a))
    rw [hb] at this; exact not_top_lt this
  · lift b to ℝ≥0 using hb
    exact lt_irrefl _ (h b hn)

theorem stop_of_events {Q : ℕ → Set Ω} (hQ : ∀ n, MeasurableSet[plus P 𝒢 (rt n)] (Q n)) {σ : Ω → WithTop ℝ≥0}
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ ω < t ↔ ∃ n, rt n < t ∧ ω ∈ Q n) : StopAE P 𝒢 σ := by
  let τ : Ω → WithTop ℝ≥0 := fun ω => inf {a | ∃ n, rt n = a ∧ ω ∈ Q n}
  have hτ : ∀ ω (t : ℝ≥0), τ ω < t ↔ ∃ n, rt n < t ∧ ω ∈ Q n := fun ω t => by
    refine inf_lt.trans ⟨?_, ?_⟩
    · rintro ⟨_, ⟨n, rfl, hn⟩, ht⟩; exact ⟨n, WithTop.coe_lt_coe.1 ht, hn⟩
    · rintro ⟨n, ht, hn⟩; exact ⟨_, ⟨n, rfl, hn⟩, WithTop.coe_lt_coe.2 ht⟩
  refine ⟨τ, isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_, ?_⟩
  · have e : {ω | τ ω < t} = ⋃ n, ⋃ _ : rt n < t, Q n := by ext ω; simp only [mem_ofPred_eq, hτ, mem_iUnion, exists_prop]
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn => (plus P 𝒢).mono hn.le _ (hQ n)
  · filter_upwards [h] with ω hω
    exact le_antisymm (le_of_lt_imp fun t ht => (hω t).2 ((hτ ω t).1 ht)) (le_of_lt_imp fun t ht => (hτ ω t).2 ((hω t).1 ht))

theorem stop_lt {τ : Ω → WithTop ℝ≥0} (h : IsStoppingTime (plus P 𝒢) τ) {s t : ℝ≥0} (hst : s ≤ t) :
    MeasurableSet[plus P 𝒢 t] {ω | τ ω < s} := h.measurableSet_lt_le hst

/-! ## The events of an exploration -/

theorem measurableSet_someIn {X : Type} [MeasurableSpace X] {B : Set X} (hB : MeasurableSet B) :
    MeasurableSet {o : Option X | ∃ x ∈ B, o = some x} := by
  have e : {o : Option X | ∃ x ∈ B, o = some x} = some '' B := by ext o; simp [eq_comm]
  rw [e]
  exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)

theorem left_event (E : Exploration γ w P 𝒢 D S H pos) (q : ℝ≥0) {B : Set (Fld leftStrip)} (hB : MeasurableSet B) :
    MeasurableSet[𝒢 q] {ω | S 0 ω ≤ q ∧ 0 < D q ω ∧ restrictField leftStrip (H q ω) ∈ B} := by
  have h1 : Measurable[𝒢 q] fun ω => if S 0 ω ≤ q ∧ 0 < D q ω then some (restrictField leftStrip (H q ω)) else none :=
    @Measurable.comp _ _ _ (𝒢 q) (@Prod.instMeasurableSpace _ _ inferInstance (𝒢 q)) _ _ _ (E.left q)
      (@Measurable.prodMk _ _ _ _ _ (𝒢 q) _ _ (@measurable_const _ _ _ (𝒢 q) (⟨q, mem_Iic.2 le_rfl⟩ : Iic q)) (@measurable_id _ (𝒢 q)))
  convert h1 (measurableSet_someIn hB) using 1
  ext ω
  by_cases h : S 0 ω ≤ q ∧ 0 < D q ω
  · simp [h]
  · simp only [mem_ofPred_eq, mem_preimage, ite_eq_right h]
    constructor
    · intro h'; exact absurd ⟨h'.1, h'.2.1⟩ h
    · rintro ⟨x, -, hx⟩; exact absurd hx (by simp)

theorem shift_event (E : Exploration γ w P 𝒢 D S H pos) {s q : ℝ≥0} (hs : s ≤ q) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet[𝒢 q] {ω | Together D S ω s q ∧ pos q ω - pos s ω ∈ B} := by
  have h1 : Measurable[𝒢 q] fun ω => if Together D S ω s q then some (pos q ω - pos s ω) else none :=
    @Measurable.comp _ _ _ (𝒢 q) (@Prod.instMeasurableSpace _ _ inferInstance (𝒢 q)) _ _ _ (E.shift q)
      (@Measurable.prodMk _ _ _ _ _ (𝒢 q) _ _ (@measurable_const _ _ _ (𝒢 q) ((⟨s, hs⟩, ⟨q, mem_Iic.2 le_rfl⟩) : Iic q × Iic q)) (@measurable_id _ (𝒢 q)))
  convert h1 (measurableSet_someIn hB) using 1
  ext ω
  by_cases h : Together D S ω s q
  · simp [h]
  · simp [h]

theorem tg_event (E : Exploration γ w P 𝒢 D S H pos) {s q : ℝ≥0} (hs : s ≤ q) : MeasurableSet[𝒢 q] {ω | Together D S ω s q} := by
  simpa using shift_event E hs MeasurableSet.univ

theorem sep_event (E : Exploration γ w P 𝒢 D S H pos) {s q : ℝ≥0} (hs : s ≤ q) (c : ℝ) : MeasurableSet[𝒢 q] {ω | c < D s ω} :=
  𝒢.mono hs _ (E.adapted s measurableSet_Ioi)

theorem zero_event (E : Exploration γ w P 𝒢 D S H pos) {s q : ℝ≥0} (hs : s ≤ q) : MeasurableSet[𝒢 q] {ω | s < S 0 ω} := by
  have h := (𝒢.mono hs _ (E.stop 0 s)).compl
  convert h using 1
  ext ω; exact WithTop.coe_lt_coe.symm.trans (not_le (α := WithTop ℝ≥0)).symm

end MoT.S06P2
