import IGBlueprint.Laws

/-! Two transports of a fixed conditional law, for the noise step of node 34.3
(also used by node 34.4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-- A constant conditional law is kept when the condition is replaced by a
measurable function of it. -/
theorem given_const_comp {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {J : Measure Ω} {G : Ω → X} {F : Ω → Y}
    {μ : Measure Y} (h : Given J G F (fun _ => μ)) {g : X → Z} (hg : Measurable g)
    {G' : Ω → Z} (hG' : G' =ᵐ[J] g ∘ G) : Given J G' F (fun _ => μ) := by
  obtain ⟨hG, hF, _, hpr, hrect⟩ := h
  have hG'm : AEMeasurable G' J := (hg.comp_aemeasurable hG).congr hG'.symm
  refine ⟨hG'm, hF, aemeasurable_const, ?_, fun A B hA hB => ?_⟩
  · by_cases hJ : J = 0
    · simp [hJ]
    · have : (ae (J.map G)).NeBot := by
        rw [ae_neBot]
        intro h0
        exact hJ (Measure.measure_univ_eq_zero.1 (by
          rw [← preimage_univ (f := G), ← Measure.map_apply_of_aemeasurable hG .univ, h0]
          rfl))
      obtain ⟨_, hμ⟩ := hpr.exists
      exact ae_of_all _ fun _ => hμ
  · have h1 : {x | G' x ∈ A ∧ F x ∈ B} =ᵐ[J] {x | G x ∈ g ⁻¹' A ∧ F x ∈ B} := by
      filter_upwards [hG'] with x hx
      change (G' x ∈ A ∧ F x ∈ B) = (g (G x) ∈ A ∧ F x ∈ B)
      rw [hx]
      rfl
    have h2 : G' ⁻¹' A =ᵐ[J] G ⁻¹' (g ⁻¹' A) := by
      filter_upwards [hG'] with x hx
      change (G' x ∈ A) = (g (G x) ∈ A)
      rw [hx]
      rfl
    rw [measure_congr h1, hrect _ _ (hg hA) hB, Measure.restrict_congr_set h2]

/-- A fixed conditional law passes to a measurable event of the condition, a
function of the condition and a function of the observed variable. -/
theorem given_glue {Ω Y V G' F' : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace V]
    [MeasurableSpace G'] [MeasurableSpace F'] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Y} {U : Ω → V} {ν : Measure V} (hN : Given P X U (fun _ => ν))
    {s : Set Ω} {E : Set Y} (hE : MeasurableSet E) (hs : s =ᵐ[P] X ⁻¹' E)
    {Φ : Y → G'} (hΦ : Measurable Φ) {Ψ : V → F'} (hΨ : Measurable Ψ)
    {G₁ : Ω → G'} (hG : G₁ =ᵐ[P.restrict s] Φ ∘ X)
    {F₁ : Ω → F'} (hF : F₁ =ᵐ[P.restrict s] Ψ ∘ U) :
    Given (P.restrict s) G₁ F₁ (fun _ => ν.map Ψ) := by
  obtain ⟨hX, hU, _, hpr, hrect⟩ := hN
  have hXs : AEMeasurable X (P.restrict s) := hX.restrict
  have hUs : AEMeasurable U (P.restrict s) := hU.restrict
  have hGm : AEMeasurable G₁ (P.restrict s) := (hΦ.comp_aemeasurable hXs).congr hG.symm
  have hFm : AEMeasurable F₁ (P.restrict s) := (hΨ.comp_aemeasurable hUs).congr hF.symm
  have hν : IsProbabilityMeasure ν := by
    have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
    obtain ⟨_, h1⟩ := hpr.exists
    exact h1
  refine ⟨hGm, hFm, aemeasurable_const, ae_of_all _ fun _ =>
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 hν, fun A B hA hB => ?_⟩
  have hXE : ∀ C : Set Y, MeasurableSet C →
      P (X ⁻¹' C ∩ s) = P (X ⁻¹' (C ∩ E)) := by
    intro C _
    apply measure_congr
    rw [preimage_inter]
    exact ae_eq_set_inter (ae_eq_refl _) hs
  have h1 : (P.restrict s) {x | G₁ x ∈ A ∧ F₁ x ∈ B} =
      P {x | X x ∈ Φ ⁻¹' A ∩ E ∧ U x ∈ Ψ ⁻¹' B} := by
    have e1 : {x | G₁ x ∈ A ∧ F₁ x ∈ B} =ᵐ[P.restrict s]
        {x | X x ∈ Φ ⁻¹' A ∧ U x ∈ Ψ ⁻¹' B} := by
      filter_upwards [hG, hF] with x hx hy
      change (G₁ x ∈ A ∧ F₁ x ∈ B) = (Φ (X x) ∈ A ∧ Ψ (U x) ∈ B)
      rw [hx, hy]
      rfl
    rw [measure_congr e1, Measure.restrict_apply₀' (NullMeasurableSet.congr
      (hX.nullMeasurable hE) hs.symm)]
    apply measure_congr
    filter_upwards [hs] with x hx
    have hx' : (x ∈ s) = (X x ∈ E) := hx
    change ((X x ∈ Φ ⁻¹' A ∧ U x ∈ Ψ ⁻¹' B) ∧ x ∈ s) =
      ((X x ∈ Φ ⁻¹' A ∧ X x ∈ E) ∧ U x ∈ Ψ ⁻¹' B)
    rw [hx']
    exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have h2 : (P.restrict s) (G₁ ⁻¹' A) = P (X ⁻¹' (Φ ⁻¹' A ∩ E)) := by
    have e2 : G₁ ⁻¹' A =ᵐ[P.restrict s] X ⁻¹' (Φ ⁻¹' A) := by
      filter_upwards [hG] with x hx
      change (G₁ x ∈ A) = (Φ (X x) ∈ A)
      rw [hx]
      rfl
    rw [measure_congr e2, Measure.restrict_apply₀' (NullMeasurableSet.congr
      (hX.nullMeasurable hE) hs.symm)]
    exact hXE _ (hΦ hA)
  rw [h1, hrect _ _ ((hΦ hA).inter hE) (hΨ hB), setLIntegral_const, setLIntegral_const,
    h2, Measure.map_apply hΨ hB]

end IGBlueprint.Lib.N34_3

end
