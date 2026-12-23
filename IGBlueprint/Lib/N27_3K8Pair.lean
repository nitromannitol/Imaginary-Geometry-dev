import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N28_2FinNoise

/-!
# Node 27.3, piece K8: two conditionally independent readings

`pair_law`: the joint law of a variable and of two readings with the product rule. `pair_ac`: absolute
continuity of the two single laws gives absolute continuity of the joint law. `exists_same`: a fact which
holds almost surely on one space passes to a space with a dominated reading.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3K8

open IGBlueprint IGBlueprint.Lib.N25_1Fin

variable {Ω Ω' X E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E]

/-- The product rule for two readings given `f`. -/
def TwoCI (P : Measure Ω) (f : Ω → X) (C : Fin 2 → Ω → E) : Prop :=
  ∀ D₀ D₁ : Set E, MeasurableSet D₀ → MeasurableSet D₁ →
    cp (observed f) P (C 0 ⁻¹' D₀ ∩ C 1 ⁻¹' D₁) =ᵐ[P]
      fun x => cp (observed f) P (C 0 ⁻¹' D₀) x * cp (observed f) P (C 1 ⁻¹' D₁) x

theorem pair_law {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} {C : Fin 2 → Ω → E}
    (hf : Measurable f) (hC : ∀ i, Measurable (C i)) (hI : TwoCI P f C) :
    P.map (fun x => (f x, C 0 x, C 1 x)) =
      P.map f ⊗ₘ (condDistrib (C 0) f P ×ₖ condDistrib (C 1) f P) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hf.aemeasurable).2 inferInstance
  have hm : Measurable fun x => (f x, C 0 x, C 1 x) := hf.prodMk ((hC 0).prodMk (hC 1))
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 inferInstance
  refine Measure.ext_prod₃_iff.2 fun {s t u} hs ht hu => ?_
  have hA : MeasurableSet (C 0 ⁻¹' t ∩ C 1 ⁻¹' u) := (hC 0 ht).inter (hC 1 hu)
  rw [Measure.map_apply hm (hs.prod (ht.prod hu)), Measure.compProd_apply_prod hs (ht.prod hu),
    setLIntegral_map hs (Kernel.measurable_coe _ (ht.prod hu)) hf]
  have e0 := condDistrib_ae_eq_condExp (μ := P) hf (hC 0) ht
  have e1 := condDistrib_ae_eq_condExp (μ := P) hf (hC 1) hu
  have h1 : P.real (f ⁻¹' s ∩ (C 0 ⁻¹' t ∩ C 1 ⁻¹' u)) =
      ∫ x in f ⁻¹' s, (condDistrib (C 0) f P (f x)).real t * (condDistrib (C 1) f P (f x)).real u ∂P := by
    have h2 := setIntegral_condExp (m := observed f) (μ := P) hf.comap_le (ind_int (P := P) hA) ⟨s, hs, rfl⟩
    rw [setIntegral_indicator hA] at h2
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, smul_eq_mul,
      mul_one] at h2
    rw [← h2]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hI t u ht hu, e0, e1] with x x1 x2 x3
    rw [x2, x3]; exact x1
  have h3 : ∀ x, (condDistrib (C 0) f P ×ₖ condDistrib (C 1) f P) (f x) (t ×ˢ u) =
      ENNReal.ofReal ((condDistrib (C 0) f P (f x)).real t * (condDistrib (C 1) f P (f x)).real u) := fun x => by
    rw [Kernel.prod_apply_prod, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
  simp only [h3]
  rw [← ofReal_integral_eq_lintegral_ofReal, ← h1, ofReal_measureReal]
  · rfl
  · refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · exact ((((Kernel.measurable_coe _ ht).comp hf).ennreal_toReal).mul
        (((Kernel.measurable_coe _ hu).comp hf).ennreal_toReal)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      exact (mul_le_mul measureReal_le_one measureReal_le_one measureReal_nonneg zero_le_one).trans_eq (mul_one 1)
  · exact ae_of_all _ fun x => mul_nonneg measureReal_nonneg measureReal_nonneg

/-- **Domination of the pair from the domination of its members.** -/
theorem pair_ac {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} {C : Fin 2 → Ω → E}
    (hf : Measurable f) (hC : ∀ i, Measurable (C i)) (hI : TwoCI P f C)
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {f' : Ω' → X} {C' : Fin 2 → Ω' → E}
    (hf' : Measurable f') (hC' : ∀ i, Measurable (C' i)) (hI' : TwoCI P' f' C')
    (h : ∀ i, P.map (fun x => (f x, C i x)) ≪ P'.map fun x => (f' x, C' i x)) :
    P.map (fun x => (f x, C 0 x, C 1 x)) ≪ P'.map fun x => (f' x, C' 0 x, C' 1 x) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hf.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P') hf'.aemeasurable).2 inferInstance
  rw [pair_law hf hC hI, pair_law hf' hC' hI']
  have h1 : ∀ i, P.map f ≪ P'.map f' ∧
      ∀ᵐ y ∂P.map f, condDistrib (C i) f P y ≪ condDistrib (C' i) f' P' y := fun i => by
    have h2 := h i
    rw [← compProd_map_condDistrib hf.aemeasurable (hC i).aemeasurable,
      ← compProd_map_condDistrib hf'.aemeasurable (hC' i).aemeasurable,
      Measure.absolutelyContinuous_compProd_iff] at h2
    exact ⟨h2.1, h2.2.kernel_of_compProd⟩
  refine Measure.AbsolutelyContinuous.compProd (h1 0).1 ?_
  filter_upwards [(h1 0).2, (h1 1).2] with y y0 y1
  rw [Kernel.prod_apply, Kernel.prod_apply]
  exact y0.prod y1

omit [Nonempty E] in
/-- **A fact passes to a space with a dominated reading.** -/
theorem exists_same {S : Type} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure S} [IsProbabilityMeasure Λ] {F : Ω → E}
    (hF : AEMeasurable F P) {R : S → E} (hR : Measurable R) (hac : P.map F ≪ Λ.map R) {q : S → Prop}
    (hq : ∀ᵐ s ∂Λ, q s) : ∀ᵐ x ∂P, ∃ s, q s ∧ R s = F x := by
  obtain ⟨J, -, -, h2, h3, h4, -⟩ := N28_2Fin.exists_conditional_sample P Λ hF hR hac
  refine h4 (fun y => q y.2 ∧ R y.2 = F y.1) ?_
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le hq), h3] with y y1 y2 using ⟨y1, y2⟩

end IGBlueprint.Lib.N27_3K8
