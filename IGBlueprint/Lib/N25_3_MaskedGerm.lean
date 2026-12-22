import IGBlueprint.Lib.N25_3_FullWindow
import IGBlueprint.Lib.N25_3_LocalKernel

/-! 25.3: the germ mean for the window with the full case removed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem MaskedGerm {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : Measurable A) (hle : ∀ x, A x ≤ b.U) (hc : Containment b P h A)
    (ht : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    (had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (if A x = b.U then (⊥ : Window) else A x)) :
    ∃ M : Ω → Fld b.U, SplitMean b P
      (readSigma P (fun x => (A x, b.gauge.pin (M x)))) h
      (fun x => (if A x = b.U then (⊥ : Window) else A x)) M := by
  have hrec : Recovers P A (fun x => (if A x = b.U then (⊥ : Window) else A x)) :=
    ⟨ha.aemeasurable, fun V => if V = b.U then ⊥ else V,
      Measurable.ite (FullWindow b.U) measurable_const measurable_id,
      Eventually.of_forall fun _ => rfl⟩
  have hne : (points b.U).Nonempty := by
    rcases hb with h | h
    · exact h.1.1
    · rw [h.1]; exact ⟨0, mem_univ _⟩
  have hwall : ∀ x, (b.wall (if A x = b.U then (⊥ : Window) else A x)).Nonempty := by
    intro x
    by_cases hA : A x = b.U
    · rw [if_pos hA]
      obtain ⟨z, hz⟩ := hne
      exact ⟨z, hz, id⟩
    · rw [if_neg hA, nonempty_iff_ne_empty]
      intro he
      exact hA (le_antisymm (hle x) (sdiff_eq_empty.1 he))
  have hDle : ∀ x, (if A x = b.U then (⊥ : Window) else A x) ≤ b.U := by
    intro x
    split_ifs
    exacts [bot_le, hle x]
  obtain ⟨M, _, hM⟩ := N25_1.germMean_of_local hb ht hh (Z := A) ha.aemeasurable hrec hDle had
    (Eventually.of_forall hwall) (fun W hW _ => LocalKernel hb hh ha hle hc hW)
  exact ⟨M, hM⟩

end IGBlueprint.Lib.N25_3
