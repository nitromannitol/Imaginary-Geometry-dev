import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1ResampleKernel
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A field law whose exterior given the retained field is unchanged
by the marked history is recovered exactly by resampling that
exterior. This accommodates any sigma-finite marked history law. -/
theorem resample_recovers_joint {R X Y : Type} [MeasurableSpace R] [MeasurableSpace X]
    [MeasurableSpace Y] {J : Measure (R×X)} [SigmaFinite J]
    {H : X→Y} (hH : Measurable H)
    [SigmaFinite (J.map Prod.fst)]
    (K : Kernel R X) [IsMarkovKernel K] (hK : Given J Prod.fst Prod.snd K)
    (L : Kernel Y X) [IsMarkovKernel L]
    (hL : ∀ᵐ r∂J.map Prod.fst,Given (K r) H id L) :
    (J ⊗ₘ L.comap (H∘Prod.snd) (hH.comp measurable_snd)).map
      (fun z : (R×X)×X=>(z.1.1,z.2))=J := by
  let M := K.map H
  haveI : IsMarkovKernel M := Kernel.IsMarkovKernel.map _ hH
  have hPair := given_sigmaFinite_pair measurable_fst measurable_snd hK
  have hObs : J.map (fun z=>(z.1,H z.2))=J.map Prod.fst ⊗ₘ M := by
    have hGiven : Given J Prod.fst (H∘Prod.snd) M :=
      N20_0.given_kernel_congr (N29_2.given_comp_output hK hH)
        (ae_of_all _ fun r=>(Kernel.map_apply K hH r).symm)
    exact given_sigmaFinite_pair measurable_fst (hH.comp measurable_snd) hGiven
  rw [resample_kernel_pair measurable_fst (hH.comp measurable_snd) L hObs]
  refine Eq.trans (Measure.compProd_congr ?_) (show (J.map Prod.fst) ⊗ₘ K=J by simpa using hPair.symm)
  filter_upwards [hL] with r hr
  ext B hB
  rw [Kernel.comp_apply]
  have he := hr.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,id_eq,preimage_univ,Measure.restrict_univ] at he
  rw [show M r=(K r).map H from Kernel.map_apply _ hH _,Measure.bind_apply hB L.measurable.aemeasurable,
    lintegral_map (L.measurable_coe hB) hH]
  exact he.symm

end IGBlueprint.Lib.N22_1
