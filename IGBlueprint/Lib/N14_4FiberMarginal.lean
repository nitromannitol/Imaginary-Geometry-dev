import IGBlueprint.Lib.N14_4Fiber

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- A marginal of the conditional fiber is the specified conditional law of
that observable given the observed data. -/
theorem given_of_ae_fiber_marginal {Ω X Y : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G)
    {K : X → Measure Y}
    (h : ∀ᵐ x ∂P.map F, (condDistrib id F P x).map G = K x) : Given P F G K := by
  let κ := condDistrib G F P
  have hmap : κ =ᵐ[P.map F] (condDistrib id F P).map G :=
    condDistrib_comp hF.aemeasurable aemeasurable_id hG
  have hκK : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hmap, h] with x hx hk
    rw [hx, Kernel.map_apply _ hG, hk]
  have hκ : Given P F G κ := by
    refine ⟨hF.aemeasurable, hG.aemeasurable, κ.measurable.aemeasurable,
      Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
    change P ((fun ω => (F ω,G ω)) ⁻¹' (A ×ˢ B)) = _
    rw [← Measure.map_apply (hF.prodMk hG) (hA.prod hB), ← compProd_map_condDistrib hF.aemeasurable hG.aemeasurable]
    rw [Measure.compProd_apply_prod hA hB, setLIntegral_map hA (κ.measurable_coe hB) hF]
  exact N14_1.given_kernel_congr hκ hκK

end IGBlueprint.Lib.N14_4
