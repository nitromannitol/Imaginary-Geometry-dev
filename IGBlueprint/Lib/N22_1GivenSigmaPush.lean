import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Transport a conditional kernel through a measurable sample map
when the observation has sigma-finite intensity. -/
theorem given_sigmaFinite_push {Ω Z H Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace H] [MeasurableSpace Y]
    {P : Measure Ω} {I : Ω→Z} (hI : Measurable I)
    {R : Z→H} {F : Z→Y} (hR : Measurable R) (hF : Measurable F)
    [SigmaFinite (P.map (R∘I))]
    {K : Kernel H Y} [IsMarkovKernel K]
    (hK : Given P (R∘I) (F∘I) K) : Given (P.map I) R F K := by
  have h := given_sigmaFinite_pair (hR.comp hI) (hF.comp hI) hK
  change P.map ((fun z=>(R z,F z))∘I)=P.map (R∘I) ⊗ₘ K at h
  rw [←Measure.map_map (hR.prodMk hF) hI,←Measure.map_map hR hI] at h
  haveI : SigmaFinite ((P.map I).map R) := by rw [Measure.map_map hR hI]; infer_instance
  refine ⟨hR.aemeasurable,hF.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have he := congrArg (fun μ : Measure (H×Y)=>μ (A×ˢB)) h
  rw [Measure.map_apply (hR.prodMk hF) (hA.prod hB),Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (K.measurable_coe hB) hR] at he
  exact he

end IGBlueprint.Lib.N22_1
