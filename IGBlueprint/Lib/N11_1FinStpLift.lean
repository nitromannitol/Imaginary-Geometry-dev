import IGBlueprint.Lib.N11_1FinStpDefs

/-! # Node 11.1, `Step`: a coupling of two images lifts to the sources -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpLift

variable {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Y]

/-- The conditional law of the source given its image. -/
abbrev back (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Y) : Kernel Y Ω := condDistrib id X P

theorem back_mem {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Y} (hX : Measurable X) {C : Set Y}
    (hC : MeasurableSet C) : ∀ᵐ y ∂P.map X, back P X y (X ⁻¹' C) = C.indicator 1 y := by
  have h1 : (P.map X) ⊗ₘ back P X = P.map fun ω => (X ω, id ω) :=
    compProd_map_condDistrib hX.aemeasurable measurable_id.aemeasurable
  have hm : MeasurableSet {p : Y × Ω | p.1 ∈ C ↔ X p.2 ∈ C} :=
    (measurable_fst hC).iff ((hX.comp measurable_snd) hC)
  have h2 : ∀ᵐ p ∂(P.map X) ⊗ₘ back P X, p.1 ∈ C ↔ X p.2 ∈ C := by
    rw [h1, ae_map_iff (hX.prodMk measurable_id).aemeasurable hm]
    exact Eventually.of_forall fun ω => Iff.rfl
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with y hy
  have := IsMarkovKernel.isProbabilityMeasure (κ := back P X) y
  by_cases h : y ∈ C
  · rw [indicator_of_mem h, Pi.one_apply]
    exact (measure_congr (eventuallyEqSet_univ.2 (hy.mono fun ω hω => hω.1 h))).trans measure_univ
  · rw [indicator_of_notMem h]
    exact measure_mono_null (fun ω (hω : X ω ∈ C) => (fun hh => h (hh.2 hω) : ¬ (y ∈ C ↔ X ω ∈ C))) hy

theorem back_null {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Y} (hX : Measurable X) {A : Set Ω}
    (hA : MeasurableSet A) (h0 : P A = 0) : ∀ᵐ y ∂P.map X, back P X y A = 0 := by
  have h1 : (P.map X) ⊗ₘ back P X = P.map fun ω => (X ω, id ω) :=
    compProd_map_condDistrib hX.aemeasurable measurable_id.aemeasurable
  have h2 : ∀ᵐ p ∂(P.map X) ⊗ₘ back P X, p.2 ∈ Aᶜ := by
    rw [h1, ae_map_iff (hX.prodMk measurable_id).aemeasurable (measurable_snd hA.compl)]
    exact measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with y hy
  exact measure_eq_zero_iff_ae_notMem.2 hy

variable {Ω₀ Ω₁ Y₀ Y₁ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [StandardBorelSpace Ω₀]
  [StandardBorelSpace Ω₁] [MeasurableSpace Y₀] [MeasurableSpace Y₁]

/-- **Lift of a coupling.** -/
theorem exists_lift (P₀ : Measure Ω₀) (P₁ : Measure Ω₁) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {X₀ : Ω₀ → Y₀} {X₁ : Ω₁ → Y₁} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁) (J : Measure (Y₀ × Y₁))
    [IsProbabilityMeasure J] (h0 : J.map Prod.fst ≪ P₀.map X₀) (h1 : J.map Prod.snd ≪ P₁.map X₁) :
    ∃ J' : Measure (Ω₀ × Ω₁), IsProbabilityMeasure J' ∧ J'.map Prod.fst ≪ P₀ ∧ J'.map Prod.snd ≪ P₁ ∧
      J'.map (Prod.map X₀ X₁) = J := by
  have : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  have : Nonempty Ω₁ := nonempty_of_isProbabilityMeasure P₁
  set κ : Kernel (Y₀ × Y₁) (Ω₀ × Ω₁) := back P₀ X₀ ∥ₖ back P₁ X₁ with hκ
  have hJ (E : Set (Ω₀ × Ω₁)) (hE : MeasurableSet E) : (J.bind κ) E = ∫⁻ y, κ y E ∂J :=
    Measure.bind_apply hE κ.aemeasurable
  have hrect (A : Set Ω₀) (B : Set Ω₁) (y : Y₀ × Y₁) :
      κ y (A ×ˢ B) = back P₀ X₀ y.1 A * back P₁ X₁ y.2 B := Kernel.parallelComp_apply_prod A B
  have hf {q : Y₀ → Prop} (h : ∀ᵐ y ∂P₀.map X₀, q y) : ∀ᵐ y ∂J, q y.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (h0.ae_le h)
  have hs {q : Y₁ → Prop} (h : ∀ᵐ y ∂P₁.map X₁, q y) : ∀ᵐ y ∂J, q y.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (h1.ae_le h)
  have hprob : IsProbabilityMeasure (J.bind κ) := by
    refine ⟨?_⟩
    rw [hJ _ MeasurableSet.univ]
    simp
  refine ⟨J.bind κ, hprob, ?_, ?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [Measure.map_apply measurable_fst hA, hJ _ (measurable_fst hA), lintegral_eq_zero_iff
      (κ.measurable_coe (measurable_fst hA))]
    filter_upwards [hf (back_null hX₀ hA hA0)] with y hy
    have := hrect A univ y
    rw [prod_univ, hy, zero_mul] at this
    exact this
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [Measure.map_apply measurable_snd hA, hJ _ (measurable_snd hA), lintegral_eq_zero_iff
      (κ.measurable_coe (measurable_snd hA))]
    filter_upwards [hs (back_null hX₁ hA hA0)] with y hy
    have := hrect univ A y
    rw [univ_prod, hy, mul_zero] at this
    exact this
  · have hm := hX₀.prodMap hX₁
    have : IsProbabilityMeasure ((J.bind κ).map (Prod.map X₀ X₁)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hprob
    refine Measure.ext_prod fun {C D} hC hD => ?_
    rw [Measure.map_apply hm (hC.prod hD), hJ _ (hm (hC.prod hD))]
    have e : ∀ᵐ y ∂J, κ y (Prod.map X₀ X₁ ⁻¹' C ×ˢ D) = (C ×ˢ D).indicator 1 y := by
      filter_upwards [hf (back_mem hX₀ hC), hs (back_mem hX₁ hD)] with y hy hz
      rw [show Prod.map X₀ X₁ ⁻¹' C ×ˢ D = (X₀ ⁻¹' C) ×ˢ (X₁ ⁻¹' D) from rfl, hrect, hy, hz]
      by_cases h : y.1 ∈ C <;> by_cases h' : y.2 ∈ D <;> simp [indicator, h, h']
    rw [lintegral_congr_ae e, lintegral_indicator_one (hC.prod hD)]

end IGBlueprint.Lib.N11_1FinStpLift
