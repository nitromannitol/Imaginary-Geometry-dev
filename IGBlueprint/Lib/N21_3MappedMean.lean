import IGBlueprint.Lib.N21_3TestMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint

/-- Two observed conditional expectations with nested records transport
their tower identity to the common law of the observations. -/
theorem mapped_mean_tower {Ω Y H E : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω→Y} (hR : Measurable R)
    {F G : Y→H} (hF : Measurable F) (hG : Measurable G)
    (hle : observed F≤observed G)
    {X : Ω→E} (hX : Integrable X P) {a b : H→E}
    (ha : Measurable a) (hb : Measurable b)
    (hae : P[X|readSigma P (F ∘ R)]=ᵐ[P] a ∘ F ∘ R)
    (hbe : P[X|readSigma P (G ∘ R)]=ᵐ[P] b ∘ G ∘ R) :
    (P.map R)[b ∘ G|readSigma (P.map R) F]=ᵐ[P.map R] a ∘ F := by
  let Q := P.map R
  haveI : IsFiniteMeasure Q := Measure.isFiniteMeasure_map P R
  have hp : Integrable (a ∘ F ∘ R) P := integrable_condExp.congr hae
  have hq : Integrable (b ∘ G ∘ R) P := integrable_condExp.congr hbe
  have hpa : Integrable (a ∘ F) Q :=
    (integrable_map_measure (ha.comp hF).aestronglyMeasurable hR.aemeasurable).2 hp
  have hqb : Integrable (b ∘ G) Q :=
    (integrable_map_measure (hb.comp hG).aestronglyMeasurable hR.aemeasurable).2 hq
  have hAm : Measurable[readSigma Q F] (a ∘ F) :=
    measurable_readSigma Q ha (ha.comp hF) (fun _=>rfl)
  have hle' : observed (F ∘ R)≤observed (G ∘ R) := by
    rw [observed,observed,← MeasurableSpace.comap_comp,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hle
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (readSigma_le Q F) hqb
    (fun _ _ _=>hpa.integrableOn) (fun A hA _=>?_) hAm.aestronglyMeasurable
  obtain ⟨B,hB,hAB⟩ := known_of_readSigma Q F hA
  have hAB' : A=ᵐ[Q] B := hAB.mono fun _ h=>propext h
  obtain ⟨C,hC,rfl⟩ := hB
  have hC' : MeasurableSet[readSigma P (F ∘ R)] (R ⁻¹' (F ⁻¹' C)) := by
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hR (hF hC),_,⟨C,hC,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  rw [setIntegral_congr_set hAB',setIntegral_congr_set hAB',
    setIntegral_map (hF hC) hpa.aestronglyMeasurable hR.aemeasurable,
    setIntegral_map (hF hC) hqb.aestronglyMeasurable hR.aemeasurable]
  change (∫ x in R ⁻¹' (F ⁻¹' C),(a ∘ F ∘ R) x ∂P)=(∫ x in R ⁻¹' (F ⁻¹' C),(b ∘ G ∘ R) x ∂P)
  rw [integral_congr_ae (ae_restrict_of_ae hae.symm),
    integral_congr_ae (ae_restrict_of_ae hbe.symm),
    setIntegral_condExp (readSigma_le P (F ∘ R)) hX hC',
    setIntegral_condExp (readSigma_le P (G ∘ R)) hX ((readSigma_mono P hle') _ hC')]

end IGBlueprint.Lib.N21_3
