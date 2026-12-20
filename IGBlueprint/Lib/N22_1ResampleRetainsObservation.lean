import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Resampling a field from its kernel given the retained observation
preserves that observation almost surely, even when the initial
sample carries additional path information. -/
theorem resample_retains_observation {Ω X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
    {P : Measure Ω} [SigmaFinite P] {Q : Measure Y}
    {H : Ω→X} {G : Y→X} (hH : Measurable H) (hG : Measurable G)
    [SigmaFinite (Q.map G)] (hLaw : P.map H=Q.map G)
    (L : Kernel X Y) [IsMarkovKernel L] (hL : Given Q G id L) :
    ∀ᵐ z∂P ⊗ₘ L.comap H hH,G z.2=H z.1 := by
  have hpair := given_sigmaFinite_pair hG measurable_id hL
  let S : Set (X×Y) := {z | G z.2=z.1}
  have hS : MeasurableSet S := measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
  have hAE : ∀ᵐ x∂Q.map G,∀ᵐ y∂L x,G y=x := by
    apply (Measure.ae_compProd_iff hS).1
    rw [←hpair]
    exact (ae_map_iff (hG.prodMk measurable_id).aemeasurable hS).2 (ae_of_all _ fun _=>rfl)
  have h := ae_of_ae_map hH.aemeasurable (hLaw.symm ▸ hAE)
  exact Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hG.comp measurable_snd) (hH.comp measurable_fst)) h

end IGBlueprint.Lib.N22_1
