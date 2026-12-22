import IGBlueprint.Lib.N25_3_FullWindow
import IGBlueprint.Lib.N25_3Union
import IGBlueprint.Lib.N30_2ReadIndependence
import IGBlueprint.Lib.N25_1RecordMeas

/-! 25.3: containment for the record which forgets the full window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem Censored {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : Measurable A) (hle : ∀ x, A x ≤ b.U) (hc : Containment b P h A)
    {W : Window} (hw : W ≤ b.U) :
    let D : Ω → Option Window := (fun x =>
      if b.wall (if A x = b.U then ⊥ else A x) ⊆ points W then some (A x) else none)
    Measurable D ∧ ∀ S, MeasurableSet S →
      condExp (readSigma P h) P ((D ⁻¹' S).indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (b.gauge.localize W ∘ h)) P ((D ⁻¹' S).indicator (1 : Ω → ℝ)) := by
  intro D
  have hV : Measurable fun x => if A x = b.U then (⊥ : Window) else A x :=
    Measurable.ite (ha (FullWindow b.U)) measurable_const ha
  have hwall : MeasurableSet {x | b.wall (if A x = b.U then (⊥ : Window) else A x) ⊆ points W} :=
    hV (N30_2ContainmentEvent.measurableSet_wall_subset_open b.U W.isOpen)
  have hD : Measurable D :=
    Measurable.ite hwall (N25_1.measurable_option_some.comp ha) measurable_const
  refine ⟨hD, ?_⟩
  have hbot : points (⊥ : Window) = ∅ := rfl
  have key : ∀ S : Set (Option Window), MeasurableSet S → none ∉ S →
      condExp (readSigma P h) P ((D ⁻¹' S).indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (b.gauge.localize W ∘ h)) P ((D ⁻¹' S).indicator (1 : Ω → ℝ)) := by
    intro S hS hn
    set B : Set Window :=
      if W = b.U then Option.some ⁻¹' S else (Option.some ⁻¹' S) \ {V | V = b.U} with hB
    have hS' : MeasurableSet (Option.some ⁻¹' S : Set Window) := N25_1.measurable_option_some hS
    have hBm : MeasurableSet B := by
      rw [hB]
      split_ifs
      exacts [hS', hS'.diff (FullWindow b.U)]
    have hacc : ∀ x, (b.wall (if A x = b.U then (⊥ : Window) else A x) ⊆ points W ∧
        some (A x) ∈ S) ↔ (b.wall (A x) ⊆ points W ∧ A x ∈ B) := by
      intro x
      by_cases hWU : W = b.U
      · have hsub : ∀ C : Window, b.wall C ⊆ points W := fun C z hz => by
          rw [hWU]; exact hz.1
        simp only [hsub, true_and, hB, if_pos hWU, mem_preimage]
      · rw [hB, if_neg hWU]
        by_cases hA : A x = b.U
        · have hno : ¬ b.wall (⊥ : Window) ⊆ points W := by
            intro hcon
            refine hWU (le_antisymm hw fun z hz => hcon ⟨hz, ?_⟩)
            rw [hbot]; exact id
          rw [if_pos hA]
          constructor
          · exact fun h => absurd h.1 hno
          · exact fun h => absurd hA h.2.2
        · rw [if_neg hA]
          exact ⟨fun h => ⟨h.1, h.2, hA⟩, fun h => ⟨h.1, h.2.1⟩⟩
    have he : D ⁻¹' S = {x | b.wall (A x) ⊆ points W ∧ A x ∈ B} := by
      ext x
      rw [mem_setOf_eq, ← hacc x, mem_preimage]
      by_cases hx : b.wall (if A x = b.U then (⊥ : Window) else A x) ⊆ points W
      · rw [show D x = some (A x) from if_pos hx]
        exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
      · rw [show D x = none from if_neg hx]
        exact ⟨fun h => absurd h hn, fun h => absurd h.1 hx⟩
    rw [he]
    exact hc W hw B hBm
  intro S hS
  by_cases hn : none ∈ S
  · have h1 := key Sᶜ hS.compl (fun h => h hn)
    have hDS : MeasurableSet (D ⁻¹' Sᶜ) := hD hS.compl
    have hi : Integrable ((D ⁻¹' Sᶜ).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hDS
    have e : (D ⁻¹' S).indicator (1 : Ω → ℝ) =
        (fun _ => (1 : ℝ)) - (D ⁻¹' Sᶜ).indicator (1 : Ω → ℝ) := by
      funext x
      by_cases hx : D x ∈ S <;> simp [hx]
    have hsub : ∀ m : MeasurableSpace Ω, m ≤ mΩ →
        condExp m P ((D ⁻¹' S).indicator (1 : Ω → ℝ)) =ᵐ[P]
          fun x => 1 - condExp m P ((D ⁻¹' Sᶜ).indicator (1 : Ω → ℝ)) x := by
      intro m hm
      rw [e]
      refine (condExp_sub (integrable_const (1 : ℝ)) hi m).trans (Eventually.of_forall fun x => ?_)
      rw [Pi.sub_apply, condExp_const hm]
    refine (hsub _ (N30_2ReadIndependence.readSigma_le_ambient h)).trans
      (Filter.EventuallyEq.trans ?_
        (hsub _ (N30_2ReadIndependence.readSigma_le_ambient _)).symm)
    exact h1.mono fun x hx => by simp only [hx]
  · exact key S hS hn

end IGBlueprint.Lib.N25_3
