import IGBlueprint.Lib.N22_1GivenCount

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A common conditional probability kernel remains a conditional
kernel after countably many (possibly infinite total intensity) pieces
are added. -/
theorem given_sum {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {ι : Type*} [Countable ι] {Q : ι→Measure Ω} {H : Ω→X} {F : Ω→Y}
    (hH : Measurable H) (hF : Measurable F) (K : Kernel X Y) [IsMarkovKernel K]
    (hQ : ∀ i,Given (Q i) H F K) : Given (Measure.sum Q) H F K := by
  refine ⟨hH.aemeasurable,hF.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  change (Measure.sum Q) (H ⁻¹' A ∩ F ⁻¹' B)=_
  rw [Measure.sum_apply _ ((hH hA).inter (hF hB)),Measure.restrict_sum _ (hH hA),lintegral_sum_measure]
  congr 1
  funext i
  exact (hQ i).2.2.2.2 A B hA hB

/-- A conditional law remains valid after multiplying a measure by a
constant intensity. -/
theorem given_scale {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    (K : Kernel X Y) [IsMarkovKernel K] (hQ : Given Q H F K) (c : ℝ≥0∞) : Given (c • Q) H F K := by
  refine ⟨hH.aemeasurable,hF.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  rw [Measure.smul_apply,Measure.restrict_smul,lintegral_smul_measure,hQ.2.2.2.2 A B hA hB,smul_eq_mul]

end IGBlueprint.Lib.N22_1
