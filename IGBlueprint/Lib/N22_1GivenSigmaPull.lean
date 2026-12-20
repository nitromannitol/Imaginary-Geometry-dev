import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Pull back a conditional kernel to a source sample through a
measurable map. The rectangle identity is preserved for arbitrary
sigma-finite intensities. -/
theorem given_sigmaFinite_pull {Ω Z X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {I : Ω→Z} (hI : Measurable I)
    {H : Z→X} {F : Z→Y} (hH : Measurable H) (hF : Measurable F)
    (K : Kernel X Y) [IsMarkovKernel K] (hK : Given (P.map I) H F K) :
    Given P (H∘I) (F∘I) K := by
  refine ⟨(hH.comp hI).aemeasurable,(hF.comp hI).aemeasurable,
    K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have h := hK.2.2.2.2 A B hA hB
  have hm : MeasurableSet {z : Z|H z∈A ∧ F z∈B} := (hH hA).inter (hF hB)
  rw [Measure.map_apply hI hm] at h
  change P (I ⁻¹' {z | H z∈A ∧ F z∈B})=∫⁻ ω in H ⁻¹' A,((fun a=>K a B)∘H) ω ∂P.map I at h
  rw [setLIntegral_map (hH hA) ((K.measurable_coe hB).comp hH) hI] at h
  exact h

end IGBlueprint.Lib.N22_1
