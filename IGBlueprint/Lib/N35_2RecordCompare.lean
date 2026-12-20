import IGBlueprint.Lib.N21_2RecordCompare

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_2 LQGMetric

/-- Equality of conditional Gaussian characters on two coupled experiments
implies equality of their common observed record and field laws. The
record on the second experiment may be finer than the common record. -/
theorem common_record_field_eq {Ω H H' : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace H']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {P₁ P₂ : Measure DiskPair}
    {f₁ f₂ : Ω → DiskPair} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hQ₁ : Q.map f₁ = P₁) (hQ₂ : Q.map f₂ = P₂)
    {R₁ : DiskPair → H} {R₂ : DiskPair → H'} {J : H' → H}
    (hR₁ : Measurable R₁) (hR₂ : Measurable R₂) (hJ : Measurable J)
    (hR : R₁ ∘ f₁ =ᵐ[Q] J ∘ R₂ ∘ f₂)
    {M₁ M₂ : DiskPair → DiskField} {A₁ A₂ : DiskPair → Set ℂ}
    (hM : M₁ ∘ f₁ =ᵐ[Q] M₂ ∘ f₂) (hA : A₁ ∘ f₁ =ᵐ[Q] A₂ ∘ f₂)
    (h₁ : GreenGiven P₁ (readSigma P₁ R₁) Prod.snd M₁ A₁)
    (h₂ : GreenGiven P₂ (readSigma P₂ R₂) Prod.snd M₂ A₂) :
    P₁.map (fun x => (R₁ x,x.2)) = P₂.map (fun x => (J (R₂ x),x.2)) := by
  haveI : IsProbabilityMeasure P₁ := hQ₁ ▸ (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure P₂ := hQ₂ ▸ (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).2 inferInstance
  let F₁ (x : DiskPair) := (R₁ x,x.2)
  let F₂ (x : DiskPair) := (J (R₂ x),x.2)
  have hF₁ : Measurable F₁ := hR₁.prodMk measurable_snd
  have hF₂ : Measurable F₂ := (hJ.comp hR₂).prodMk measurable_snd
  apply Measure.ext_prod
  intro S T hS hT
  let E₁ := R₁ ⁻¹' S
  let E₂ := (J ∘ R₂) ⁻¹' S
  let D₁ := f₁ ⁻¹' E₁
  let D₂ := f₂ ⁻¹' E₂
  have hE₁ : MeasurableSet E₁ := hR₁ hS
  have hE₂ : MeasurableSet E₂ := (hJ.comp hR₂) hS
  have hD : D₁ =ᵐ[Q] D₂ := hR.mono fun x hx => by change (R₁ (f₁ x) ∈ S) = (J (R₂ (f₂ x)) ∈ S); rw [show R₁ (f₁ x) = J (R₂ (f₂ x)) from hx]
  have hmap₁ : (Q.restrict D₁).map f₁ = P₁.restrict E₁ := by
    rw [← Measure.restrict_map hf₁ hE₁,hQ₁]
  have hmap₂ : (Q.restrict D₁).map f₂ = P₂.restrict E₂ := by
    rw [Measure.restrict_congr_set hD,← Measure.restrict_map hf₂ hE₂,hQ₂]
  have hES₁ : MeasurableSet[readSigma P₁ R₁] E₁ :=
    MeasurableSpace.measurableSet_generateFrom ⟨hE₁,E₁,⟨S,hS,rfl⟩,ae_of_all _ fun _ => Iff.rfl⟩
  have hES₂ : MeasurableSet[readSigma P₂ R₂] E₂ :=
    MeasurableSpace.measurableSet_generateFrom ⟨hE₂,E₂,⟨J ⁻¹' S,hJ hS,rfl⟩,ae_of_all _ fun _ => Iff.rfl⟩
  have hEq : (Q.restrict D₁).map (Prod.snd ∘ f₁)=(Q.restrict D₁).map (Prod.snd ∘ f₂) := by
    apply diskField_map_eq_of_char_finite (measurable_snd.comp hf₁) (measurable_snd.comp hf₂)
    intro φ
    let χ (x : DiskPair) := cis (x.2 φ)
    have hχ : Measurable χ := (show Measurable cis from by unfold cis; fun_prop).comp ((measurable_distOn_apply φ).comp measurable_snd)
    have hi (P : Measure DiskPair) [IsFiniteMeasure P] : Integrable χ P :=
      Integrable.of_bound hχ.aestronglyMeasurable 1 (ae_of_all _ fun x => (IGBlueprint.Lib.norm_cis _).le)
    let C₁ := P₁[χ | readSigma P₁ R₁]
    let C₂ := P₂[χ | readSigma P₂ R₂]
    have hC₁ : AEStronglyMeasurable C₁ P₁ := (integrable_condExp (μ := P₁) (f := χ) (m := readSigma P₁ R₁)).aestronglyMeasurable
    have hC₂ : AEStronglyMeasurable C₂ P₂ := (integrable_condExp (μ := P₂) (f := χ) (m := readSigma P₂ R₂)).aestronglyMeasurable
    have he₁ : ∀ᵐ x∂Q,C₁ (f₁ x)=charGaussian (M₁ (f₁ x) φ) (greenCov (A₁ (f₁ x)) φ φ) :=
      by
        have hh : ∀ᵐ y ∂Q.map f₁, C₁ y = charGaussian (M₁ y φ) (greenCov (A₁ y) φ φ) := by rw [hQ₁]; exact h₁.2.2 φ
        exact ae_of_ae_map hf₁.aemeasurable hh
    have he₂ : ∀ᵐ x∂Q,C₂ (f₂ x)=charGaussian (M₂ (f₂ x) φ) (greenCov (A₂ (f₂ x)) φ φ) :=
      by
        have hh : ∀ᵐ y ∂Q.map f₂, C₂ y = charGaussian (M₂ y φ) (greenCov (A₂ y) φ φ) := by rw [hQ₂]; exact h₂.2.2 φ
        exact ae_of_ae_map hf₂.aemeasurable hh
    have he : C₁ ∘ f₁=ᵐ[Q.restrict D₁] C₂ ∘ f₂ := ae_restrict_of_ae (by
      filter_upwards [he₁,he₂,hM,hA] with x hx₁ hx₂ hm ha
      change C₁ (f₁ x)=C₂ (f₂ x)
      rw [hx₁,hx₂,show M₁ (f₁ x)=M₂ (f₂ x) from hm,show A₁ (f₁ x)=A₂ (f₂ x) from ha])
    calc
      (∫ x,cis ((Prod.snd ∘ f₁) x φ)∂Q.restrict D₁) = (∫ x,χ x∂P₁.restrict E₁) := by
        rw [← hmap₁,integral_map hf₁.aemeasurable hχ.aestronglyMeasurable]
        rfl
      _ = (∫ x,C₁ x∂P₁.restrict E₁) :=
        (setIntegral_condExp (IGBlueprint.Lib.N21_3.readSigma_le P₁ _) (hi P₁) hES₁).symm
      _ = (∫ x,C₁ (f₁ x)∂Q.restrict D₁) := by rw [← hmap₁,integral_map hf₁.aemeasurable (hmap₁.symm ▸ hC₁.restrict)]
      _ = (∫ x,C₂ (f₂ x)∂Q.restrict D₁) := integral_congr_ae he
      _ = (∫ x,C₂ x∂P₂.restrict E₂) := by rw [← hmap₂,integral_map hf₂.aemeasurable (hmap₂.symm ▸ hC₂.restrict)]
      _ = (∫ x,χ x∂P₂.restrict E₂) :=
        setIntegral_condExp (IGBlueprint.Lib.N21_3.readSigma_le P₂ _) (hi P₂) hES₂
      _ = (∫ x,cis ((Prod.snd ∘ f₂) x φ)∂Q.restrict D₁) := by
        rw [← hmap₂,integral_map hf₂.aemeasurable hχ.aestronglyMeasurable]
        rfl
  have hEq' := congrArg (fun μ : Measure DiskField=>μ T) hEq
  rw [← Measure.map_map measurable_snd hf₁,← Measure.map_map measurable_snd hf₂,hmap₁,hmap₂,
    Measure.map_apply measurable_snd hT,Measure.map_apply measurable_snd hT,
    Measure.restrict_apply (measurable_snd hT),Measure.restrict_apply (measurable_snd hT)] at hEq'
  rw [Measure.map_apply hF₁ (hS.prod hT),Measure.map_apply hF₂ (hS.prod hT)]
  have he₁ : F₁ ⁻¹' (S ×ˢ T) = Prod.snd ⁻¹' T ∩ E₁ := by ext x; simp [F₁,E₁,and_comm]
  have he₂ : F₂ ⁻¹' (S ×ˢ T) = Prod.snd ⁻¹' T ∩ E₂ := by ext x; simp [F₂,E₂,and_comm]
  rwa [he₁,he₂]

end IGBlueprint.Lib.N35_2
