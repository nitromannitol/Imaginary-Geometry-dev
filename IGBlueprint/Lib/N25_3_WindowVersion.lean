import IGBlueprint.Lib.N25_1Positive

/-! 25.3: a measurable version of the window inside the domain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem WindowVersion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : AEMeasurable A P) (hal : ∀ᵐ x ∂P, b.allowed (A x)) (hc : Containment b P h A) :
    ∃ D : Ω → Window, Measurable D ∧ (∀ x, D x ≤ b.U) ∧ A =ᵐ[P] D ∧ Containment b P h D := by
  set D : Ω → Window := fun x => if ha.mk A x ≤ b.U then ha.mk A x else ⊥ with hD
  have hDm : Measurable D :=
    Measurable.ite (ha.measurable_mk (N25_1.measurableSet_le_window b.U)) ha.measurable_mk
      measurable_const
  have hDle : ∀ x, D x ≤ b.U := by
    intro x
    simp only [hD]
    split_ifs with h1
    exacts [h1, bot_le]
  have hAD : A =ᵐ[P] D := by
    filter_upwards [ha.ae_eq_mk, hal] with x h1 h2
    have h3 : ha.mk A x ≤ b.U := h1 ▸ h2.1
    simp only [hD, if_pos h3]
    exact h1
  refine ⟨D, hDm, hDle, hAD, fun O hO B hB => ?_⟩
  have hE : ({x | b.wall (D x) ⊆ points O ∧ D x ∈ B}.indicator fun _ => (1 : ℝ)) =ᵐ[P]
      ({x | b.wall (A x) ⊆ points O ∧ A x ∈ B}.indicator fun _ => (1 : ℝ)) := by
    refine indicator_ae_eq_of_ae_eq_set (hAD.mono fun x hx => propext ?_)
    change (b.wall (D x) ⊆ points O ∧ D x ∈ B) ↔ (b.wall (A x) ⊆ points O ∧ A x ∈ B)
    rw [hx]
  exact (condExp_congr_ae hE).trans ((hc O hO B hB).trans (condExp_congr_ae hE).symm)

end IGBlueprint.Lib.N25_3
