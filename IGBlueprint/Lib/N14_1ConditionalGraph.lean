import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- A measurable reconstruction may read both the conditioning observation
and the conditional field. Its law given the observation is the corresponding
pointwise image of the conditional field law. -/
theorem given_dependent_output {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} (hF : Measurable F) {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {T : X × Y → Z} (hT : Measurable T) :
    Given P F (fun ω => T (F ω,G ω)) (fun x => (K x).map (fun y => T (x,y))) := by
  obtain ⟨κ,hκ,hκK,hκlaw⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  let η : Kernel X Z := (Kernel.id ×ₖ κ).map T
  have hη (x : X) : η x = (κ x).map (fun y => T (x,y)) := by
    rw [show η = (Kernel.id ×ₖ κ).map T from rfl,Kernel.map_apply _ hT,
      Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hT measurable_prodMk_left]
    rfl
  have hm (x : X) : Measurable (fun y : Y => T (x,y)) :=
    hT.comp measurable_prodMk_left
  have hprob (x : X) : IsProbabilityMeasure (η x) := by
    rw [hη]
    exact (Measure.isProbabilityMeasure_map_iff (hm x).aemeasurable).2 inferInstance
  have hGiven : Given P F (fun ω => T (F ω,G ω)) η := by
    refine ⟨hF.aemeasurable,hT.comp_aemeasurable (hF.aemeasurable.prodMk hG.2.1),
      η.measurable.aemeasurable,ae_of_all _ hprob,?_⟩
    intro A B hA hB
    let S := {p : X × Y | p.1 ∈ A ∧ T p ∈ B}
    have hS : MeasurableSet S := (measurable_fst hA).inter (hT hB)
    change P ((fun ω => (F ω,G ω)) ⁻¹' S) = _
    rw [← Measure.map_apply_of_aemeasurable (hF.aemeasurable.prodMk hG.2.1) hS,hκlaw,
      Measure.compProd_apply hS,← setLIntegral_map hA (η.measurable_coe hB) hF]
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,hη,Measure.map_apply (hm x) hB]
      congr 1
      ext y
      simp [S,hx]
    · rw [indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' S = ∅ := by ext y; simp [S,hx]
      rw [he,measure_empty]
  refine given_kernel_congr hGiven ?_
  filter_upwards [hκK] with x hx
  rw [hη,hx]

end IGBlueprint.Lib.N14_1
