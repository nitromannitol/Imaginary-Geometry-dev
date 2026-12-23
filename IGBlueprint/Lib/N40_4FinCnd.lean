import IGBlueprint.Lib.N40_4FinFac

/-!
# Node 40.4: a variable which is independent of the data keeps its law given the data
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω X Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {J : Measure Ω} [IsProbabilityMeasure J] {F : Ω → X} {Y : Ω → Z}

/-- The conditional law of the sample. -/
theorem given_self (hF : AEMeasurable F J) : Given J F id (condDistrib id F J) := by
  refine ⟨hF, aemeasurable_id, (condDistrib id F J).measurable.aemeasurable, ae_of_all _ fun _ => inferInstance,
    fun A B hA hB => ?_⟩
  have h1 := compProd_map_condDistrib (μ := J) (X := F) (Y := id) hF aemeasurable_id
  have h2 : J {ω | F ω ∈ A ∧ id ω ∈ B} = (J.map fun ω => (F ω, id ω)) (A ×ˢ B) :=
    (Measure.map_apply_of_aemeasurable (hF.prodMk aemeasurable_id) (hA.prod hB)).symm
  rw [h2, ← h1, Measure.compProd_apply_prod hA hB, Measure.restrict_map_of_aemeasurable hF hA,
    lintegral_map' ((condDistrib id F J).measurable_coe hB).aemeasurable hF.restrict]

/-- **The law is kept.** -/
theorem cond_indep (hF : AEMeasurable F J) (hY : Measurable Y) (h : IndepFun F Y J) :
    Conditional J F id fun _ μ => HasLawOn μ Y (J.map Y) := by
  have hp : IsProbabilityMeasure (J.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  refine ⟨_, given_self hF, ?_⟩
  have h1 := condDistrib_comp (μ := J) (X := F) (Y := id) hF aemeasurable_id hY
  have h2 : condDistrib Y F J =ᵐ[J.map F] Kernel.const X (J.map Y) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hF hY.aemeasurable ?_
    rw [(indepFun_iff_map_prod_eq_prod_map_map hF hY.aemeasurable).1 h, Measure.compProd_const]
  filter_upwards [h1, h2] with x a1 a2
  refine ⟨hY.aemeasurable, ?_⟩
  have h3 : condDistrib (Y ∘ id) F J x = (condDistrib id F J x).map Y := by rw [a1, Kernel.map_apply _ hY]
  rw [← h3]; exact a2

end IGBlueprint.Lib.N40_4Fin
