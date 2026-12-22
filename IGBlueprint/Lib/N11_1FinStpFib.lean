import IGBlueprint.Lib.N11_1FinStpDefs
import IGBlueprint.Lib.N11_1FinFac

/-! # Node 11.1, `Step`: the conditional laws of a coupling

`fibres`: the conditional law of a coupling given the record of its first side. Because the two records
determine each other, it is also the conditional law given the record of the second side (`fibre_eq`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinStpDefs

section

variable {Ω Z S : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace S] [StandardBorelSpace S]
  {J : Measure Ω} [IsProbabilityMeasure J]

omit [StandardBorelSpace S] in
/-- The conditional law of a side is absolutely continuous to the conditional law of the reference. -/
theorem fibre_ac {P : Measure Z} [IsProbabilityMeasure P] {Y : Ω → Z} (hY : Measurable Y) {g : Z → S}
    (hg : Measurable g) (h : J.map Y ≪ P) :
    ∀ᵐ x ∂J, (condDistrib id (g ∘ Y) J (g (Y x))).map Y ≪ condDistrib id g P (g (Y x)) := by
  have hG : Measurable (g ∘ Y) := hg.comp hY
  have h1 : (J.map (g ∘ Y)) ⊗ₘ condDistrib Y (g ∘ Y) J ≪ (P.map g) ⊗ₘ condDistrib id g P := by
    rw [compProd_map_condDistrib hG.aemeasurable hY.aemeasurable,
      compProd_map_condDistrib hg.aemeasurable aemeasurable_id]
    have e : J.map (fun a => ((g ∘ Y) a, Y a)) = (J.map Y).map fun z => (g z, id z) := by
      rw [Measure.map_map (hg.prodMk measurable_id) hY]
      rfl
    rw [e]
    exact h.map (hg.prodMk measurable_id)
  have h2 := ae_of_ae_map hG.aemeasurable h1.kernel_of_compProd
  have h3 := ae_of_ae_map hG.aemeasurable
    (condDistrib_comp (μ := J) hG.aemeasurable aemeasurable_id hY)
  filter_upwards [h2, h3] with x h4 h5
  have h6 : condDistrib Y (g ∘ Y) J (g (Y x)) = (condDistrib id (g ∘ Y) J (g (Y x))).map Y := by
    rw [← Kernel.map_apply _ hY]
    exact h5
  rw [← h6]
  exact h4

omit [StandardBorelSpace S] in
/-- Two records which determine each other have the same conditional laws. -/
theorem fibre_eq {G₀ G₁ : Ω → S} (h0 : Measurable G₀) (h1 : Measurable G₁) {φ ψ : S → S}
    (hφ : Measurable φ) (hψ : Measurable ψ) (e1 : ∀ᵐ x ∂J, G₁ x = φ (G₀ x))
    (e0 : ∀ᵐ x ∂J, G₀ x = ψ (G₁ x)) :
    ∀ᵐ x ∂J, condDistrib id G₁ J (G₁ x) = condDistrib id G₀ J (G₀ x) := by
  have key : J.map (fun x => (G₁ x, id x)) = (J.map G₁) ⊗ₘ ((condDistrib id G₀ J).comap ψ hψ) := by
    ext E hE
    have hE' : MeasurableSet ((fun p : S × Ω => (φ p.1, p.2)) ⁻¹' E) :=
      ((hφ.comp measurable_fst).prodMk measurable_snd) hE
    have e2 : J.map (fun x => (G₁ x, id x)) E =
        J.map (fun x => (G₀ x, id x)) ((fun p : S × Ω => (φ p.1, p.2)) ⁻¹' E) := by
      rw [Measure.map_apply (h1.prodMk measurable_id) hE, Measure.map_apply (h0.prodMk measurable_id) hE']
      refine measure_congr ?_
      filter_upwards [e1] with x hx
      refine propext ?_
      change (G₁ x, id x) ∈ E ↔ (φ (G₀ x), id x) ∈ E
      rw [hx]
    rw [e2, ← compProd_map_condDistrib h0.aemeasurable aemeasurable_id, Measure.compProd_apply hE',
      Measure.compProd_apply hE, lintegral_map (Kernel.measurable_kernel_prodMk_left hE') h0,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hE) h1]
    refine lintegral_congr_ae ?_
    filter_upwards [e1, e0] with x hx hx'
    rw [Kernel.comap_apply, ← hx', hx]
    rfl
  have h2 := ae_of_ae_map h1.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd h1.aemeasurable aemeasurable_id key)
  filter_upwards [h2, e0] with x h3 h4
  rw [h3, Kernel.comap_apply, ← h4]

omit [StandardBorelSpace S] in
/-- Almost sure events and the conditional laws. -/
theorem fibre_iff {G : Ω → S} (hG : Measurable G) {D : Set Ω} (hD : MeasurableSet D) :
    (∀ᵐ x ∂J, x ∈ D) ↔ ∀ᵐ x ∂J, ∀ᵐ y ∂condDistrib id G J (G x), y ∈ D := by
  have h1 : MeasurableSet {p : S × Ω | p.2 ∈ D} := measurable_snd hD
  have h2 := Measure.ae_compProd_iff (μ := J.map G) (κ := condDistrib id G J) h1
  rw [compProd_map_condDistrib hG.aemeasurable aemeasurable_id,
    ae_map_iff (hG.prodMk measurable_id).aemeasurable h1] at h2
  refine Iff.trans h2 (ae_map_iff hG.aemeasurable ?_)
  exact (Kernel.measurable_kernel_prodMk_left (κ := condDistrib id G J) h1.compl)
    (measurableSet_singleton 0)

omit [StandardBorelSpace S] in
theorem fibre_down {G : Ω → S} (hG : Measurable G) {Q : Set Ω} (hQ : ∀ᵐ x ∂J, x ∈ Q) :
    ∀ᵐ x ∂J, ∀ᵐ y ∂condDistrib id G J (G x), y ∈ Q := by
  obtain ⟨B, hBQ, hB, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have h1 : ∀ᵐ x ∂J, x ∈ Bᶜ := measure_eq_zero_iff_ae_notMem.1 hB0
  filter_upwards [(fibre_iff hG hB.compl).1 h1] with x hx
  exact hx.mono fun y hy => by_contra fun hn => hy (hBQ hn)

/-- The conditional law is carried by the fibre. -/
theorem fibre_same {G : Ω → S} (hG : Measurable G) :
    ∀ᵐ x ∂J, ∀ᵐ y ∂condDistrib id G J (G x), G y = G x := by
  have h1 : MeasurableSet {p : S × Ω | G p.2 = p.1} :=
    measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
  have h2 : ∀ᵐ p ∂(J.map G) ⊗ₘ condDistrib id G J, G p.2 = p.1 := by
    rw [compProd_map_condDistrib hG.aemeasurable aemeasurable_id,
      ae_map_iff (hG.prodMk measurable_id).aemeasurable h1]
    exact Eventually.of_forall fun x => rfl
  exact ae_of_ae_map hG.aemeasurable (Measure.ae_ae_of_ae_compProd h2)

end

/-- **(F)** The conditional laws of a coupling whose sides determine the records of each other. -/
theorem fibres : Fibres := by
  intro Ω₀ Ω₁ S _ _ _ _ _ _ _ _ P₀ P₁ _ _ J _ g₀ g₁ hg₀ hg₁ hJ₀ hJ₁ ⟨Q, hQ, hQQ⟩
  have : Nonempty S := ⟨g₀ (Classical.arbitrary Ω₀)⟩
  have h0 : Measurable (g₀ ∘ Prod.fst : Ω₀ × Ω₁ → S) := hg₀.comp measurable_fst
  have h1 : Measurable (g₁ ∘ Prod.snd : Ω₀ × Ω₁ → S) := hg₁.comp measurable_snd
  obtain ⟨φ, hφ, e1⟩ := N11_1FinFac.factor (P := J) h0 h1 hQ fun x hx y hy => (hQQ x hx y hy).1
  obtain ⟨ψ, hψ, e0⟩ := N11_1FinFac.factor (P := J) h1 h0 hQ fun x hx y hy => (hQQ x hx y hy).2
  refine ⟨fun x => condDistrib id (g₀ ∘ Prod.fst) J (g₀ x.1), fun x => inferInstance, ?_,
    fibre_ac measurable_fst hg₀ hJ₀, ?_, fun R hR => fibre_down h0 hR,
    fun D hD h => (fibre_iff h0 hD).2 h⟩
  · filter_upwards [hQ, fibre_same (J := J) h0, fibre_down h0 hQ] with x hx h2 h3
    filter_upwards [h2, h3] with y h4 h5
    exact ⟨h4, (hQQ y h5 x hx).1 h4⟩
  · filter_upwards [fibre_eq h0 h1 hφ hψ e1 e0, fibre_ac measurable_snd hg₁ hJ₁] with x h2 h3
    have h4 : condDistrib id (g₁ ∘ Prod.snd) J (g₁ x.2) = condDistrib id (g₀ ∘ Prod.fst) J (g₀ x.1) := h2
    rwa [h4] at h3

end IGBlueprint.Lib.N11_1FinStpDefs
