import IGBlueprint.Lib.N21_2CommonMean
import IGBlueprint.Lib.N21_2FiniteChar
import IGBlueprint.Lib.N21_3Chart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair LQGMetric

/-- Two joints on a common radial experiment with the same stopped
Gaussian character have the same field law jointly with the record. -/
theorem disk_record_joint_eq {H : Type} [MeasurableSpace H]
    {P₁ P₂ : Measure DiskPair} {Q : Measure (DiskPair × DiskField)} [IsProbabilityMeasure Q]
    (hQ₁ : Q.map Prod.fst=P₁) (hQ₂ : Q.map (fun x=>(x.1.1,x.2))=P₂)
    {R : Radial→H} (hR : Measurable R)
    {M₁ M₂ : Radial→DiskField} {A : Radial→Set ℂ}
    (hM : ∀ᵐ x∂Q,M₁ x.1.1=M₂ x.1.1)
    (h₁ : GreenGiven P₁ (readSigma P₁ (R ∘ Prod.fst)) Prod.snd (M₁ ∘ Prod.fst) (A ∘ Prod.fst))
    (h₂ : GreenGiven P₂ (readSigma P₂ (R ∘ Prod.fst)) Prod.snd (M₂ ∘ Prod.fst) (A ∘ Prod.fst)) :
    P₁.map (fun x=>(R x.1,x.2))=P₂.map (fun x=>(R x.1,x.2)) := by
  let f₁ : DiskPair × DiskField→DiskPair := Prod.fst
  let f₂ (x : DiskPair × DiskField) : DiskPair := (x.1.1,x.2)
  have hf₁ : Measurable f₁ := measurable_fst
  have hf₂ : Measurable f₂ := measurable_fst.fst.prodMk measurable_snd
  let F (x : DiskPair) := (R x.1,x.2)
  have hF : Measurable F := (hR.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure P₁ := hQ₁ ▸ (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure P₂ := hQ₂ ▸ (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).2 inferInstance
  apply Measure.ext_prod
  intro S T hS hT
  let E : Set DiskPair := (R ∘ Prod.fst) ⁻¹' S
  let D : Set (DiskPair × DiskField) := f₁ ⁻¹' E
  have hE : MeasurableSet E := (hR.comp measurable_fst) hS
  have hD : MeasurableSet D := hf₁ hE
  have hD₂ : f₂ ⁻¹' E=D := rfl
  have hmap₁ : (Q.restrict D).map f₁=P₁.restrict E := by rw [← Measure.restrict_map hf₁ hE];exact congrArg (fun P=>P.restrict E) hQ₁
  have hmap₂ : (Q.restrict D).map f₂=P₂.restrict E := by rw [← hD₂,← Measure.restrict_map hf₂ hE];exact congrArg (fun P=>P.restrict E) hQ₂
  have hES (P : Measure DiskPair) : MeasurableSet[readSigma P (R ∘ Prod.fst)] E :=
    MeasurableSpace.measurableSet_generateFrom ⟨hE,E,⟨S,hS,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hEq : (Q.restrict D).map (Prod.snd ∘ f₁)=(Q.restrict D).map (Prod.snd ∘ f₂) := by
    apply diskField_map_eq_of_char_finite (measurable_snd.comp hf₁) (measurable_snd.comp hf₂)
    intro φ
    let χ (x : DiskPair) := cis (x.2 φ)
    have hχ : Measurable χ := (show Measurable cis from by unfold cis;fun_prop).comp ((measurable_distOn_apply φ).comp measurable_snd)
    have hi (P : Measure DiskPair) [IsFiniteMeasure P] : Integrable χ P :=
      Integrable.of_bound hχ.aestronglyMeasurable 1 (ae_of_all _ fun x=> (IGBlueprint.Lib.norm_cis _).le)
    let C₁ := P₁[χ | readSigma P₁ (R ∘ Prod.fst)]
    let C₂ := P₂[χ | readSigma P₂ (R ∘ Prod.fst)]
    have hC₁ : AEStronglyMeasurable C₁ P₁ := (integrable_condExp (μ:=P₁) (f:=χ) (m:=readSigma P₁ (R ∘ Prod.fst))).aestronglyMeasurable
    have hC₂ : AEStronglyMeasurable C₂ P₂ := (integrable_condExp (μ:=P₂) (f:=χ) (m:=readSigma P₂ (R ∘ Prod.fst))).aestronglyMeasurable
    have he₁ : ∀ᵐ x∂Q,C₁ (f₁ x)=charGaussian (M₁ x.1.1 φ) (greenCov (A x.1.1) φ φ) := by
      have hh : ∀ᵐ y∂Q.map f₁,C₁ y=charGaussian (M₁ y.1 φ) (greenCov (A y.1) φ φ) := by rw [hQ₁];exact h₁.2.2 φ
      exact ae_of_ae_map hf₁.aemeasurable hh
    have he₂ : ∀ᵐ x∂Q,C₂ (f₂ x)=charGaussian (M₂ x.1.1 φ) (greenCov (A x.1.1) φ φ) := by
      have hh : ∀ᵐ y∂Q.map f₂,C₂ y=charGaussian (M₂ y.1 φ) (greenCov (A y.1) φ φ) := by rw [hQ₂];exact h₂.2.2 φ
      exact ae_of_ae_map hf₂.aemeasurable hh
    have he : C₁ ∘ f₁=ᵐ[Q.restrict D] C₂ ∘ f₂ := ae_restrict_of_ae (by
      filter_upwards [he₁,he₂,hM] with x h₁x h₂x hx
      change C₁ (f₁ x)=C₂ (f₂ x)
      rw [h₁x,h₂x,hx])
    calc
      (∫ x,cis ((Prod.snd ∘ f₁) x φ)∂Q.restrict D) = (∫ x,χ x∂P₁.restrict E) := by
        rw [← hmap₁,integral_map hf₁.aemeasurable hχ.aestronglyMeasurable]
        rfl
      _ = (∫ x,C₁ x∂P₁.restrict E) :=
        (setIntegral_condExp (IGBlueprint.Lib.N21_3.readSigma_le P₁ _) (hi P₁) (hES P₁)).symm
      _ = (∫ x,C₁ (f₁ x)∂Q.restrict D) := by
        rw [← hmap₁,integral_map hf₁.aemeasurable (hmap₁.symm ▸ hC₁.restrict)]
      _ = (∫ x,C₂ (f₂ x)∂Q.restrict D) := integral_congr_ae he
      _ = (∫ x,C₂ x∂P₂.restrict E) := by
        rw [← hmap₂,integral_map hf₂.aemeasurable (hmap₂.symm ▸ hC₂.restrict)]
      _ = (∫ x,χ x∂P₂.restrict E) :=
        setIntegral_condExp (IGBlueprint.Lib.N21_3.readSigma_le P₂ _) (hi P₂) (hES P₂)
      _ = (∫ x,cis ((Prod.snd ∘ f₂) x φ)∂Q.restrict D) := by
        rw [← hmap₂,integral_map hf₂.aemeasurable hχ.aestronglyMeasurable]
        rfl
  have hEq' := congrArg (fun μ : Measure DiskField=>μ T) hEq
  rw [← Measure.map_map measurable_snd hf₁,← Measure.map_map measurable_snd hf₂,hmap₁,hmap₂,
    Measure.map_apply measurable_snd hT,Measure.map_apply measurable_snd hT,
    Measure.restrict_apply (measurable_snd hT),Measure.restrict_apply (measurable_snd hT)] at hEq'
  rw [Measure.map_apply hF (hS.prod hT),Measure.map_apply hF (hS.prod hT)]
  have he : F ⁻¹' (S ×ˢ T) = Prod.snd ⁻¹' T ∩ E := by ext x;simp [F,E,and_comm]
  rwa [he]

end IGBlueprint.Lib.N21_2
