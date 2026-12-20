import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Conditioning on an observation is unchanged by an arbitrary
nonnegative measurable density depending only on that observation,
including for an infinite sigma-finite intensity. -/
theorem given_weight_observation {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    (K : Kernel X Y) [IsMarkovKernel K] (h : Given P H F K)
    {d : X→ℝ≥0∞} (hd : Measurable d) : Given (P.withDensity (d ∘ H)) H F K := by
  refine ⟨hH.aemeasurable,hF.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have he : (P.restrict (F ⁻¹' B)).map H=(P.map H).withDensity (fun x=>K x B) := by
    ext D hD
    rw [Measure.map_apply hH hD,Measure.restrict_apply (hH hD),withDensity_apply _ hD]
    change P {x|H x∈D ∧ F x∈B}=∫⁻ x in D,K x B∂P.map H
    rw [h.2.2.2.2 D B hD hB,←setLIntegral_map hD (K.measurable_coe hB) hH]
  have hmap : (P.withDensity (d ∘ H)).map H=(P.map H).withDensity d := by
    ext D hD
    rw [Measure.map_apply hH hD,withDensity_apply _ (hH hD),withDensity_apply _ hD,
      setLIntegral_map hD hd hH]
    rfl
  have hS : MeasurableSet {x : Ω|H x∈A ∧ F x∈B} := (hH hA).inter (hF hB)
  rw [withDensity_apply _ hS]
  change (∫⁻ x in H ⁻¹' A ∩ F ⁻¹' B,d (H x)∂P)=_
  rw [←Measure.restrict_restrict (hH hA),←setLIntegral_map hA hd hH,he]
  rw [←setLIntegral_map hA (K.measurable_coe hB) hH,hmap,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (K.measurable_coe hB) hd hA,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hd (K.measurable_coe hB) hA]
  apply lintegral_congr
  intro x
  exact mul_comm _ _

end IGBlueprint.Lib.N22_1
