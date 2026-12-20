import IGBlueprint.Lib.N21_2GaussianMean
import IGBlueprint.Lib.N21_1DiskCovLinear
import IGBlueprint.Lib.N21_3Stop
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

theorem gaussian_of_rational_chars {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α→ℝ} (hX : Measurable X) (m v : ℝ) (hv : 0≤v)
    (h : ∀ q : ℚ, (∫ x,cis ((q:ℝ)*X x)∂μ)=charGaussian ((q:ℝ)*m) ((q:ℝ)^2*v)) :
    μ.map X=gaussianReal m v.toNNReal := by
  apply Measure.ext_of_charFun
  refine Rat.denseRange_cast.equalizer continuous_charFun continuous_charFun (funext fun q=>?_ )
  simp only [Function.comp_apply]
  rw [charFun_apply_real,integral_map hX.aemeasurable (by fun_prop),charFun_gaussianReal]
  simp_rw [← Complex.ofReal_mul]
  change (∫ x,cis ((q:ℝ)*X x)∂μ)=_
  rw [h q,charGaussian,Real.coe_toNNReal _ hv]
  congr 1
  push_cast
  ring

/-- The conditional expectation of a bounded Borel function can be
computed with the standard Borel conditional distribution even for the
completed reading sigma field. -/
theorem condExp_readSigma_condDistrib {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {H : Ω→X} {F : Ω→Y}
    (hH : Measurable H) (hF : AEMeasurable F P)
    {f : Y→ℂ} (hf : Measurable f) (hb : ∀ y,‖f y‖≤1) :
    condExp (readSigma P H) P (f ∘ F)=ᵐ[P] fun x=>∫ y,f y∂condDistrib F H P (H x) := by
  let g (x : Ω) := ∫ y,f y∂condDistrib F H P (H x)
  have hgm : Measurable (fun z : X=>∫ y,f y∂condDistrib F H P z) :=
    (hf.stronglyMeasurable.comp_measurable (measurable_snd : Measurable (Prod.snd : X×Y→Y))).integral_condDistrib.measurable
  have hRead : Measurable[readSigma P H] H := fun S hS=>
    MeasurableSpace.measurableSet_generateFrom ⟨hH hS,H ⁻¹' S,⟨S,hS,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hg : Measurable[readSigma P H] g := hgm.comp hRead
  have hi : Integrable (f ∘ F) P := Integrable.of_bound (hf.comp_aemeasurable hF).aestronglyMeasurable 1
    (ae_of_all _ fun x=>hb (F x))
  have hig : Integrable g P := by
    apply Integrable.of_bound (hgm.comp hH).aestronglyMeasurable 1
    exact ae_of_all _ fun x=>by
      change ‖∫ y,f y∂condDistrib F H P (H x)‖≤1
      simpa using (norm_integral_le_of_norm_le_const (μ:=condDistrib F H P (H x)) (ae_of_all _ hb))
  have hraw := condExp_ae_eq_integral_condDistrib hH hF hf.stronglyMeasurable hi
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (N21_3.readSigma_le P H) hi
    (fun _ _ _=>hig.integrableOn) (fun S hS _=>?_) hg.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨A,hA,hEq⟩ := N21_3.known_of_readSigma P H hS
  have he : S=ᵐ[P] A := hEq.mono fun x hx=>propext hx
  rw [setIntegral_congr_set he,setIntegral_congr_set he]
  calc ∫ x in A,g x∂P=∫ x in A,condExp (observed H) P (f ∘ F) x∂P :=
      integral_congr_ae (ae_restrict_of_ae hraw.symm)
    _=∫ x in A,(f ∘ F) x∂P := setIntegral_condExp hH.comap_le hi hA

theorem greenGiven_condDistrib_gaussian {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} {F M : Ω→DiskField}
    (hH : Measurable H) (hF : AEMeasurable F P)
    {O : Ω→Set ℂ} (hO : ∀ᵐ x∂P,IsOpen (O x) ∧ O x⊆D)
    (hG : GreenGiven P (readSigma P H) F M O) (φ : DiskTest) :
    ∀ᵐ x∂P,(condDistrib F H P (H x)).map (fun g=>g φ)=
      gaussianReal (M x φ) (greenCov (O x) φ φ).toNNReal := by
  have hChar (q : ℚ) : ∀ᵐ x∂P,
      (∫ g,cis ((q:ℝ)*g φ)∂condDistrib F H P (H x))=
      charGaussian ((q:ℝ)*M x φ) (greenCov (O x) (((q:ℝ) • φ):DiskTest) (((q:ℝ) • φ):DiskTest)) := by
    let f (g : DiskField) := cis (g ((q:ℝ) • φ))
    have hfm : Measurable f := (show Measurable cis from continuous_cis.measurable).comp (measurable_distOn_apply _)
    have he := (condExp_readSigma_condDistrib hH hF hfm (fun _=>(norm_cis _).le)).symm.trans (hG.2.2 ((q:ℝ) • φ))
    filter_upwards [he] with x hx
    simpa only [f,map_smul,smul_eq_mul,Function.comp_apply] using hx
  filter_upwards [ae_all_iff.2 hChar,hO] with x hx ho
  apply gaussian_of_rational_chars (measurable_distOn_apply φ) _ _ (disk_greenCov_self_nonneg ho.1 ho.2 φ)
  intro q
  rw [hx q,disk_greenCov_smul_left ho.1 ho.2,disk_greenCov_smul_right ho.1 ho.2]
  congr 1
  ring

end IGBlueprint.Lib.N21_2
