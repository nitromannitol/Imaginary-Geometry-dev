import IGBlueprint.Lib.N14_4
import IGBlueprint.Lib.GivenOutput

/-! Transport the two resampling rules under a common Borel isomorphism.
The rule itself is a predicate on measures and need not be measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem ae_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} (e : X ≃ᵐ Y) {p : Y → Prop} :
    (∀ᵐ y ∂P.map e, p y) ↔ ∀ᵐ x ∂P, p (e x) := by
  rw [ae_iff,ae_iff,e.map_apply]
  rfl

theorem map_conditional (e : Curve ≃ᵐ Curve) {P : Measure (Curve × Curve)}
    {F G : Curve × Curve → Curve} (hf : Measurable F)
    (hF : ∀ z, F (Prod.map e e z) = e (F z))
    (hG : ∀ z, G (Prod.map e e z) = e (G z))
    {R : Curve → Measure Curve → Prop} (h : Conditional P F G R)
    (hr : ∀ᵐ x ∂P.map F, ∀ μ, R x μ → R (e x) (μ.map e)) :
    Conditional (P.map (Prod.map e e)) F G R := by
  obtain ⟨K,hK,hR⟩ := h
  let E := e.prodCongr e
  have he : F ∘ E = e ∘ F := funext hF
  refine ⟨(fun x => (K x).map e) ∘ e.symm,?_,?_⟩
  · apply (N14_4.given_map_equiv E).mpr
    rw [he,show G ∘ E = e ∘ G from funext hG]
    exact (N14_4.given_comp_iff e.measurable e.symm.measurable e.symm_apply_apply).mpr
      (N29_2.given_comp_output hK e.measurable)
  · change ∀ᵐ x ∂(P.map E).map F, R x ((K (e.symm x)).map e)
    rw [Measure.map_map hf E.measurable,he,← Measure.map_map e.measurable hf,ae_equiv e]
    filter_upwards [hR,hr] with x hx hr
    rw [e.symm_apply_apply]
    exact hr _ hx

theorem map_both (e : Curve ≃ᵐ Curve) {P : Measure (Curve × Curve)}
    {A : Curve → Prop} {R S : Curve → Measure Curve → Prop}
    (h : IsProbabilityMeasure P ∧
      (∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve), A c) ∧
      Conditional P Prod.snd Prod.fst R ∧ Conditional P Prod.fst Prod.snd S)
    (ha : ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve), A (e c))
    (hr : ∀ᵐ x ∂P.map Prod.snd, ∀ μ, R x μ → R (e x) (μ.map e))
    (hs : ∀ᵐ x ∂P.map Prod.fst, ∀ μ, S x μ → S (e x) (μ.map e)) :
    let Q := P.map (Prod.map e e)
    IsProbabilityMeasure Q ∧ (∀ᵐ z ∂Q, ∀ c ∈ ({z.1,z.2} : Set Curve), A c) ∧
      Conditional Q Prod.snd Prod.fst R ∧ Conditional Q Prod.fst Prod.snd S := by
  let E := e.prodCongr e
  refine ⟨(Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 h.1,?_,
    map_conditional e measurable_snd (fun _ => rfl) (fun _ => rfl) h.2.2.1 hr,
    map_conditional e measurable_fst (fun _ => rfl) (fun _ => rfl) h.2.2.2 hs⟩
  apply (ae_equiv E).mpr
  filter_upwards [ha] with z hz
  rintro c (rfl|hc)
  · exact hz z.1 (by simp)
  · rw [mem_singleton_iff] at hc
    rw [hc]
    exact hz z.2 (by simp)

end IGBlueprint.Lib.N14_2
