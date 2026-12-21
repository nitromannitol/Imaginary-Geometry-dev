import IGBlueprint.Lib.N22_1ExteriorGivenCollar
import IGBlueprint.Lib.N22_1SigmaKernelUnique
import IGBlueprint.Lib.N22_1GivenPullAE
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N22_1 N21_2

/-- The exact deterministic marked-code map in a conformal coupling
induces the corresponding conditional-code identity on the source
retained field law. The field maps are the literal inverse pair on
the two local field spaces. -/
theorem conditional_chart_kernel_eq {Ω H H' Y Y' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace H'] [MeasurableSpace Y] [MeasurableSpace Y']
    [StandardBorelSpace Y'] [Nonempty Y']
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→H} {B : Ω→H'}
    {F : Ω→Y} {G : Ω→Y'} (hA : Measurable A) (hB : Measurable B) (hG : Measurable G)
    (f : H→H') (g : H'→H) (hf : Measurable f) (hg : Measurable g)
    (hfg : Function.RightInverse g f) (hAB : A=ᵐ[P] g∘B)
    (T : Y→Y') (hT : Measurable T) (hFG : G=ᵐ[P] T∘F)
    (K : Kernel H Y) (L : Kernel H' Y') [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A F K) (hL : Given P B G L) :
    ∀ᵐ h∂P.map A,(K h).map T=L (f h) := by
  let M := L.comap f hf
  have hL' : Given P B G (M∘g) := by
    have he : (M : H→Measure Y')∘g=L := by
      funext h
      rw [Function.comp_apply,Kernel.comap_apply,hfg h]
    rwa [he]
  have hBack := given_factor_observation hB g hg M.measurable (fun _=>inferInstance) hL'
  have hM : Given P A G M := RMk.given_congr hBack hAB.symm EventuallyEq.rfl
  have hK' := N20_0.given_kernel_congr (N29_2.given_comp_output hK hT)
    (ae_of_all _ fun h=>(Kernel.map_apply K hT h).symm)
  have hK'' : Given P A G (K.map T) := RMk.given_congr hK' EventuallyEq.rfl hFG.symm
  letI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  filter_upwards [given_sigmaFinite_kernel_unique hA hG (K.map T) M hK'' hM] with h hh
  rwa [Kernel.map_apply K hT,Kernel.comap_apply] at hh

/-- Apply the conditional chart comparison to a genuine coupling of
the actual marked compact source and image laws. Only the two local
field reads and deterministic output map occur in the conclusion. -/
theorem coupled_chart_kernel_eq {X X' H H' Y Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace Y] [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y']
    {P : Measure X} {Q : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C : Measure (X×X')} (hC : Coupling C P Q)
    {A : X→H} {B : X'→H'} {F : X→Y} {G : X'→Y'}
    (hA : Measurable A) (hB : Measurable B) (hG : Measurable G)
    (f : H→H') (g : H'→H) (hf : Measurable f) (hg : Measurable g)
    (hfg : Function.RightInverse g f)
    (hAB : ∀ᵐ x∂C,A x.1=g (B x.2))
    (T : Y→Y') (hT : Measurable T) (hFG : ∀ᵐ x∂C,G x.2=T (F x.1))
    (K : Kernel H Y) (L : Kernel H' Y') [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A F K) (hL : Given Q B G L) :
    ∀ᵐ h∂P.map A,(K h).map T=L (f h) := by
  letI : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst : Measurable (Prod.fst : X×X'→X)).aemeasurable).1 (hC.1.symm ▸ inferInstance)
  have hK' := given_pull_ae measurable_fst K (hC.1.symm ▸ hK)
  have hL' := given_pull_ae measurable_snd L (hC.2.symm ▸ hL)
  have h := conditional_chart_kernel_eq (hA.comp measurable_fst) (hB.comp measurable_snd)
    (hG.comp measurable_snd) f g hf hg hfg hAB T hT hFG K L hK' hL'
  rwa [←Measure.map_map hA measurable_fst,hC.1] at h

end IGBlueprint.Lib.N28_2
