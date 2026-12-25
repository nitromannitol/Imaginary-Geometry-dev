import MoT.S06P7C

/-!
# P7, part D: what is known at a try for the `k`-th entry (text 09-marks 251 to 253)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P7

open Anc6 Sk06 S06P2 S06P6

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ}
  {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {r : ℝ}

/-! ## What is known at a try -/

/-- "Their previous full marks are observed, since the preceding gaps are completed." The event: `τ` is a try for the `k`-th entry, the initial
information is in `A`, the earlier marks are in `B`. -/
theorem try_known (E : Exploration γ w P 𝒢 D S H pos) (hq : ∀ᵐ ω ∂P, Entries D S H ω r) (k : ℕ) {A : Set Ω}
    (hA : MeasurableSet[(E.stop 0).measurableSpace] A) {B : Set (Fin k → Fld quantumStrip)} (hB : MeasurableSet B)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) :
    ∃ F : Set Ω, MeasurableSet[hτ.measurableSpace] F ∧ (∀ ω ∈ F, ω ∈ Legal D S τ ∧ mode 0 (cutField H τ ω) 0 < r) ∧
      ∀ᵐ ω ∂P, ω ∈ F ↔ (τ ω ≠ ⊤ ∧ Try D S H ω r k (tm τ ω)) ∧ ω ∈ A ∧ (fun i : Fin k => mark D S H r i ω) ∈ B := by
  have hs := ent_stop (r := r) E hq
  choose σ hσ he using hs
  -- the event
  have hL := (S06P1.future_stop E hτ).1
  obtain ⟨a, ha, hae⟩ := (S06P1.future_stop E hτ).2.2.1
  have hA1 : MeasurableSet[(stop_plus (P := P) (E.stop 0)).measurableSpace] A :=
    ⟨iSup_mono (fun t => S06P2.le_plus (P := P) (𝒢 := 𝒢) t) _ hA.1, fun t => S06P2.le_plus t _ (hA.2 t)⟩
  have hA2 : MeasurableSet[hτ.measurableSpace] (A ∩ {ω | (S 0 ω : WithTop ℝ≥0) ≤ τ ω}) :=
    ((IsStoppingTime.measurableSet_min_iff (stop_plus (P := P) (E.stop 0)) hτ _).1
      (IsStoppingTime.measurableSet_inter_le (stop_plus (P := P) (E.stop 0)) hτ _ hA1)).2
  choose g hg hge using fun j : Fin k => field_known E (hσ j) hτ
  have hg' : Measurable[hτ.measurableSpace] fun ω => fun j : Fin k => g j ω := @Measurable.of_eval _ _ _ hτ.measurableSpace _ _ hg
  have hr : MeasurableSet[hτ.measurableSpace] {ω | a ω 0 < r} := (measurable_pi_apply 0).comp ha measurableSet_Iio
  have h1 := ((((Kn.of (P := P) hL).inter (Kn.of hr)).inter (Kn.of ((hσ k).measurableSet_stopping_time_le hτ).compl)).inter
    (past_known E hq (k := k) (fun j _ => ⟨σ j, hσ j, he j⟩) hτ)).inter ((Kn.of hA2).inter (Kn.of (hg' hB)))
  -- all that is true of it
  have key : ∀ᵐ ω ∂P, ω ∈ Legal D S τ ∧ mode 0 (cutField H τ ω) 0 < r ∧ (τ ω ≠ ⊤ ∧ Try D S H ω r k (tm τ ω)) ∧ ω ∈ A ∧
      (fun i : Fin k => mark D S H r i ω) ∈ B ↔ ω ∈ ((((Legal D S τ) ∩ {ω | a ω 0 < r}) ∩ {ω | σ k ω ≤ τ ω}ᶜ) ∩ Past D S H r k τ) ∩
        ((A ∩ {ω | (S 0 ω : WithTop ℝ≥0) ≤ τ ω}) ∩ (fun ω => fun j : Fin k => g j ω) ⁻¹' B) := by
    filter_upwards [ae_path E, hq, ae_all_iff.2 he, hae, ae_all_iff.2 hge] with ω p q e h2 h3
    have hmark : ω ∈ Legal D S τ → ω ∈ Past D S H r k τ → (fun j : Fin k => g j ω) = fun i : Fin k => mark D S H r i ω := fun hω hP => by
      funext j
      have h4 := hP.2 j j.2
      have hne : ent D S H r j ω ≠ ⊤ := (h4.1.trans_lt (lt_top_iff_ne_top.2 hP.1)).ne
      have e2 : tm (σ j) ω = tm (ent D S H r j) ω := by unfold tm; rw [e j]
      have hLj := ent_legal p q hne
      obtain ⟨u, hu⟩ : ∃ u, ¬ (u ∈ uIcc (tm (ent D S H r j) ω) (tm τ ω) → 0 < D u ω) := by
        by_contra hn
        push Not at hn
        exact h4.2 ⟨le_min hLj.2.1 hω.2.1, hn⟩
      rw [Classical.not_imp] at hu
      have h5 : tm (ent D S H r j) ω ≤ tm τ ω := by
        have := h4.1; rw [← coe_tm hne, ← coe_tm hP.1] at this; exact WithTop.coe_le_coe.1 this
      rw [uIcc_of_le h5] at hu
      rw [h3 j ⟨⟨by rw [← e j]; exact hne, by rw [e2]; exact hLj.2⟩, u, by rw [← e j, ← coe_tm hne]; exact WithTop.coe_le_coe.2 hu.1.1,
        by rw [← coe_tm hP.1]; exact WithTop.coe_le_coe.2 hu.1.2, le_antisymm (not_lt.1 hu.2) (p.nonneg u)⟩]
      show H _ ω = H _ ω
      rw [e2]
    constructor
    · rintro ⟨hω, h4, ⟨h5, h6⟩, h7, h8⟩
      have hP : ω ∈ Past D S H r k τ := ⟨h5, fun j hj => by rw [← coe_tm h5]; exact h6.2.2.2 j hj⟩
      refine ⟨⟨⟨⟨hω, by show a ω 0 < r; rw [← h2 hω 0]; exact h4⟩, ?_⟩, hP⟩, ⟨h7, ?_⟩, ?_⟩
      · show ¬ σ k ω ≤ τ ω
        rw [← e k, ← coe_tm h5]; exact not_le.2 h6.2.2.1
      · show (S 0 ω : WithTop ℝ≥0) ≤ τ ω
        rw [← coe_tm h5]; exact WithTop.coe_le_coe.2 hω.2.1
      · show (fun j : Fin k => g j ω) ∈ B
        rw [hmark hω hP]; exact h8
    · rintro ⟨⟨⟨⟨hω, h4⟩, h5⟩, hP⟩, ⟨h7, -⟩, h8⟩
      have h4' : mode 0 (cutField H τ ω) 0 < r := by rw [h2 hω 0]; exact h4
      refine ⟨hω, h4', ⟨hP.1, hω.2, h4', ?_, fun j hj => by rw [coe_tm hP.1]; exact hP.2 j hj⟩, h7, ?_⟩
      · rw [coe_tm hP.1, e k]; exact not_le.1 h5
      · rw [← hmark hω hP]; exact h8
  obtain ⟨F, hF1, hF2, hF3⟩ := (h1.congr key).sub hτ
  refine ⟨F, hF2, fun ω hω => ⟨(hF1 hω).1, (hF1 hω).2.1⟩, ?_⟩
  filter_upwards [hF3] with ω h
  refine h.symm.trans ⟨fun h => h.2.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1, h⟩⟩

end MoT.S06P7
