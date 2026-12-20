import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N21_2GivenIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

theorem integral_given_bounded {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {H : Ω→X} {F : Ω→Y} {K : Kernel X Y} [IsMarkovKernel K]
    (hK : Given P H F K) {f : Y→ℂ} (hf : Measurable f) (hb : ∀ y,‖f y‖≤1) :
    (∫ x,f (F x)∂P)=∫ x,(∫ y,f y∂K (H x))∂P := by
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have he : P.map (fun x=>(H x,F x))=P.map H ⊗ₘ K := by rw [hFG,Measure.compProd_congr hκK]
  have hfm : Measurable (fun z : X × Y=>f z.2) := hf.comp measurable_snd
  have hgm : Measurable (fun z : X=>∫ y,f y∂K z) := (hf.stronglyMeasurable.integral_kernel (κ:=K)).measurable
  calc
    (∫ x,f (F x)∂P) = (∫ z : X × Y,f z.2∂(P.map (fun x=>(H x,F x)))) := by
      rw [integral_map (hK.1.prodMk hK.2.1) hfm.aestronglyMeasurable]
    _ = (∫ z : X × Y,f z.2∂(P.map H ⊗ₘ K)) := by rw [he]
    _ = (∫ z,∫ y,f y∂K z∂(P.map H)) := Measure.integral_compProd
      (Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun z=>hb z.2))
    _=_ := integral_map hK.1 hgm.aestronglyMeasurable

theorem condExp_readSigma_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {H : Ω→X} {F : Ω→Y} {K : Kernel X Y} [IsMarkovKernel K]
    (hH : Measurable H) (hK : Given P H F K) {f : Y→ℂ} (hf : Measurable f) (hb : ∀ y,‖f y‖≤1) :
    condExp (readSigma P H) P (f ∘ F)=ᵐ[P] fun x=>∫ y,f y∂K (H x) := by
  let g (x : Ω) := ∫ y,f y∂K (H x)
  have hgm : Measurable (fun z : X=>∫ y,f y∂K z) := (hf.stronglyMeasurable.integral_kernel (κ:=K)).measurable
  have hRead : Measurable[readSigma P H] H := fun S hS=>
    MeasurableSpace.measurableSet_generateFrom ⟨hH hS,H ⁻¹' S,⟨S,hS,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hg : Measurable[readSigma P H] g := hgm.comp hRead
  have hi : Integrable (f ∘ F) P := Integrable.of_bound (hf.comp_aemeasurable hK.2.1).aestronglyMeasurable 1
    (ae_of_all _ fun x=>hb (F x))
  have hig : Integrable g P := by
    apply Integrable.of_bound (hgm.comp hH).aestronglyMeasurable 1
    exact ae_of_all _ fun x=>by
      change ‖∫ y,f y∂K (H x)‖≤1
      simpa using (norm_integral_le_of_norm_le_const (μ:=K (H x)) (ae_of_all _ hb))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (N21_3.readSigma_le P H) hi
    (fun _ _ _=>hig.integrableOn) (fun S hS _=>?_) hg.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨A,hA,hEq⟩ := N21_3.known_of_readSigma P H hS
  have he : S=ᵐ[P] A := hEq.mono fun x hx=>propext hx
  rw [setIntegral_congr_set he,setIntegral_congr_set he]
  obtain ⟨B,hB,rfl⟩ := hA
  exact (integral_given_bounded (given_restrict_record hK hB) hf hb).symm

theorem given_pushforward {Ω Z X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {I : Ω→Z} (hI : AEMeasurable I P)
    {H : Z→X} {F : Z→Y} {K : Kernel X Y} [IsMarkovKernel K]
    (hH : AEMeasurable H (P.map I)) (hF : AEMeasurable F (P.map I))
    (hK : Given P (H ∘ I) (F ∘ I) K) : Given (P.map I) H F K := by
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have he : P.map (fun x=>((H ∘ I) x,(F ∘ I) x))=(P.map (H ∘ I)) ⊗ₘ K := by
    rw [hFG,Measure.compProd_congr hκK]
  change P.map ((fun x=>(H x,F x)) ∘ I)=(P.map (H ∘ I)) ⊗ₘ K at he
  rw [← AEMeasurable.map_map_of_aemeasurable (hH.prodMk hF) hI,← AEMeasurable.map_map_of_aemeasurable hH hI] at he
  exact given_of_compProd_ae hH hF K he

end IGBlueprint.Lib.N21_2
