import IGBlueprint.Lib.N21_3MappedMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint

theorem pull_condExp_record {Ω Y H E : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω→Y} (hR : Measurable R)
    {F : Y→H} (hF : Measurable F)
    {a : H→E} (ha : Measurable a) {b : Y→E} (hb : Measurable b)
    (hbi : Integrable b (P.map R)) (hai : Integrable (a ∘ F) (P.map R))
    (he : (P.map R)[b|readSigma (P.map R) F]=ᵐ[P.map R] a ∘ F) :
    P[b ∘ R|readSigma P (F ∘ R)]=ᵐ[P] a ∘ F ∘ R := by
  have hbiP := (integrable_map_measure hb.aestronglyMeasurable hR.aemeasurable).1 hbi
  have haiP := (integrable_map_measure (ha.comp hF).aestronglyMeasurable hR.aemeasurable).1 hai
  have hm : Measurable[readSigma P (F ∘ R)] (a ∘ F ∘ R) :=
    measurable_readSigma P ha (ha.comp (hF.comp hR)) (fun _=>rfl)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (readSigma_le P (F ∘ R)) hbiP
    (fun _ _ _=>haiP.integrableOn) (fun A hA _=>?_) hm.aestronglyMeasurable
  obtain ⟨B,hB,hAB⟩ := known_of_readSigma P (F ∘ R) hA
  have hAB' : A=ᵐ[P] B := hAB.mono fun _ h=>propext h
  obtain ⟨C,hC,rfl⟩ := hB
  have hC' : MeasurableSet[readSigma (P.map R) F] (F ⁻¹' C) :=
    MeasurableSpace.measurableSet_generateFrom ⟨hF hC,_,⟨C,hC,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  rw [setIntegral_congr_set hAB',setIntegral_congr_set hAB']
  change (∫ x in R ⁻¹' (F ⁻¹' C),(a ∘ F) (R x) ∂P)=∫ x in R ⁻¹' (F ⁻¹' C),b (R x) ∂P
  rw [← setIntegral_map (hF hC) hai.aestronglyMeasurable hR.aemeasurable,
    ← setIntegral_map (hF hC) hbi.aestronglyMeasurable hR.aemeasurable,
    integral_congr_ae (ae_restrict_of_ae he.symm),
    setIntegral_condExp (readSigma_le (P.map R) F) hbi hC']

theorem transfer_mean_tower {Ω Y H E : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] {R : Ω→Y} (hR : Measurable R)
    (hlaw : P.map R=Q.map R)
    {F G : Y→H} (hF : Measurable F) (hG : Measurable G) (hle : observed F≤observed G)
    {X : Ω→E} (hX : Integrable X Q) {a b : H→E} (ha : Measurable a) (hb : Measurable b)
    (hae : Q[X|readSigma Q (F ∘ R)]=ᵐ[Q] a ∘ F ∘ R)
    (hbe : Q[X|readSigma Q (G ∘ R)]=ᵐ[Q] b ∘ G ∘ R) :
    P[b ∘ G ∘ R|readSigma P (F ∘ R)]=ᵐ[P] a ∘ F ∘ R := by
  have hai : Integrable (a ∘ F ∘ R) Q := integrable_condExp.congr hae
  have hbi : Integrable (b ∘ G ∘ R) Q := integrable_condExp.congr hbe
  have hai' := (integrable_map_measure (ha.comp hF).aestronglyMeasurable hR.aemeasurable).2 hai
  have hbi' := (integrable_map_measure (hb.comp hG).aestronglyMeasurable hR.aemeasurable).2 hbi
  have ht := mapped_mean_tower hR hF hG hle hX ha hb hae hbe
  rw [← hlaw] at hai' hbi' ht
  exact pull_condExp_record hR hF ha (hb.comp hG) hbi' hai' ht

end IGBlueprint.Lib.N21_3
