import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Any exact Markov disintegration of a field law can be used to
resample an observation with the correct marginal. -/
theorem given_resample_marginal {S X Y : Type}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure S} [SigmaFinite P] {Q : Measure Y}
    {H : S→X} {G : Y→X} (hH : Measurable H) (hG : Measurable G)
    (K : Kernel X Y) [IsMarkovKernel K] (hK : Given Q G id K)
    (hLaw : P.map H=Q.map G) :
    (P ⊗ₘ K.comap H hH).map Prod.snd=Q := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB,Measure.compProd_apply (measurable_snd hB)]
  change (∫⁻ s,K (H s) B∂P)=Q B
  rw [←lintegral_map (K.measurable_coe hB) hH,hLaw,lintegral_map (K.measurable_coe hB) hG]
  have he := hK.2.2.2.2 univ B MeasurableSet.univ hB
  have he' : Q B=∫⁻ ω,(K (G ω)) B∂Q := by
    simpa [preimage_univ] using he
  exact he'.symm

end IGBlueprint.Lib.N22_1
