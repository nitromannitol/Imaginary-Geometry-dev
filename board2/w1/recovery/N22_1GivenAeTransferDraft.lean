import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- An almost-everywhere identity under the aggregate field marginal
holds under almost every conditional field kernel, even if an
individual conditioned field law is singular to the aggregate. -/
theorem given_ae_of_field_marginal {Ω H X : Type} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace X]
    {P : Measure Ω} {A : Ω→H} {F : Ω→X} (hA : Measurable A) (hF : Measurable F)
    [SigmaFinite (P.map A)] {K : Kernel H X} [IsMarkovKernel K]
    (hK : Given P A F K) {E : Set X} (hE : MeasurableSet E)
    (h : ∀ᵐ y∂P.map F,y∈E) :
    ∀ᵐ a∂P.map A,∀ᵐ y∂K a,y∈E := by
  let J := P.map (fun x=>(A x,F x))
  have hpair : J=P.map A ⊗ₘ K := given_sigmaFinite_pair hA hF hK
  have hJ : ∀ᵐ z∂J,z.2∈E := by
    apply (ae_map_iff (hA.prodMk hF).aemeasurable (measurable_snd hE)).2
    exact ae_of_ae_map hF.aemeasurable h
  rw [hpair] at hJ
  exact (Measure.ae_compProd_iff (measurable_snd hE)).1 hJ

theorem given_density_eq_ae {Ω H X : Type} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace X]
    {P : Measure Ω} {A : Ω→H} {F : Ω→X} (hA : Measurable A) (hF : Measurable F)
    [SigmaFinite (P.map A)] {K : Kernel H X} [IsMarkovKernel K]
    (hK : Given P A F K) {d e : X→ℝ≥0∞} (hd : Measurable d) (he : Measurable e)
    (h : d=ᵐ[P.map F] e) : ∀ᵐ a∂P.map A,d=ᵐ[K a] e :=
  given_ae_of_field_marginal hA hF hK (measurableSet_eq_fun hd he) h

end IGBlueprint.Lib.N22_1
