import IGBlueprint.Lib.N25_6GivenRelabel
import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1

/-- Disintegrate a continuous-path experiment by the countable sample
code and map the resulting probability kernels back to the literal
original sample type. No standard Borel assumption on that type is
needed once the code has an almost-sure measurable inverse. -/
theorem exists_coded_given_id {Ω H Z : Type} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure Ω} {F : Ω→H} (hF : AEMeasurable F P)
    [SigmaFinite (P.map F)] {E : Ω→Z} {D : Z→Ω}
    (hE : Measurable E) (hD : Measurable D) (hInv : D∘E=ᵐ[P]id) :
    ∃ K : Kernel H Z,∃ _ : IsMarkovKernel K,
      Given P F E K ∧ Given P F id (K.map D) := by
  let F' := hF.mk F
  have hMap : P.map F'=P.map F := Measure.map_congr hF.ae_eq_mk.symm
  letI : SigmaFinite (P.map F') := hMap.symm ▸ inferInstance
  obtain ⟨K,hK,hGiven⟩ := exists_sigmaFinite_given (P:=P) hF.measurable_mk hE
  letI := hK
  have hGiven' : Given P F E K := RMk.given_congr hGiven hF.ae_eq_mk.symm (ae_of_all _ fun _=>rfl)
  have hDecoded : Given P F (D∘E) (K.map D) :=
    N20_0.given_kernel_congr (N29_2.given_comp_output hGiven' hD)
      (ae_of_all _ fun z=>(Kernel.map_apply K hD z).symm)
  exact ⟨K,hK,hGiven',RMk.given_congr hDecoded (ae_of_all _ fun _=>rfl) hInv⟩

/-- Lift a coded history and sample disintegration back to actual
marked histories and original paths, retaining the very same kernel. -/
theorem coded_given_id_relabel {Ω H C Z : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace C] [MeasurableSpace Z]
    {P : Measure Ω} {F : Ω→H} {E : Ω→Z} {D : Z→Ω}
    (hD : Measurable D) (hInv : D∘E=ᵐ[P]id)
    {C₁ : H→C} {C₂ : C→H} (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (hC : C₂∘C₁∘F=ᵐ[P]F)
    (K : Kernel C Z) [IsMarkovKernel K] (hK : Given P (C₁∘F) E K) :
    Given P F id ((K.map D).comap C₁ hC₁) := by
  have h := given_relabel K hK hC₂ hC₁ hC (ae_of_all _ fun _=>rfl)
  have hm := N29_2.given_comp_output h hD
  have h' : Given P F (D∘E) ((K.map D).comap C₁ hC₁) := by
    apply N20_0.given_kernel_congr hm
    exact ae_of_all _ fun x=>by rw [Kernel.comap_apply,Kernel.map_apply _ hD,Kernel.comap_apply]
  exact RMk.given_congr h' (ae_of_all _ fun _=>rfl) hInv

end IGBlueprint.Lib.N25_6
