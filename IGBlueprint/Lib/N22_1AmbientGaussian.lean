import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_2ConditionalGaussian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 N21_2 LQGMetric InteractingSLE.GFF

/-- Existence of the zero-extended Gaussian law on an arbitrary open
subdomain of a Greenian window. The characteristic functional includes
ambient tests meeting the removed set. -/
theorem exists_ambient_zb_law {U A : Window} (hU : ZBAdmissible U) (hAU : A≤U) :
    ∃ ν : Measure (Fld U), IsProbabilityMeasure ν ∧ IsZBGFFExtOn A U id ν ∧
      ∀ φ : Test U,(∫ T,cis (T φ)∂ν)=charGaussian 0 (greenCov (points A) φ φ) := by
  let P := gffLaw U (fun _=>0)
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  obtain ⟨G,hGm,hG⟩ := exists_markovMap hAU hU
  have hd := hG (isZeroBoundaryGFF_gffLaw_zero hU)
  let ν := P.map G
  haveI : IsProbabilityMeasure ν := inferInstance
  have hZ : IsZBGFFExtOn A U id ν := IsZBGFFExtOn.of_map_eq hGm measurable_id (by rw [Measure.map_id]) measurable_id hd.isZBGFFExtOn
  refine ⟨ν,inferInstance,hZ,?_⟩
  intro φ
  have hφ := hZ.gaussian.hasGaussianLaw_eval φ
  have hi := integral_exp_I_mul_of_hasGaussianLaw hφ (hZ.centered φ)
  rw [←covariance_self hφ.aemeasurable,hZ.covariance_eq'] at hi
  have he : (fun T : Fld U=>cis (T φ))=fun T=>cexp (I*(T φ:ℂ)) := by funext T;unfold cis;rw [mul_comm]
  change (∫ T : Fld U,cexp (I*(T φ:ℂ))∂ν)=_ at hi
  rw [he,hi]
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  dsimp [points]
  ring

theorem ambient_shift_char {U A : Window} {ν : Measure (Fld U)} [IsProbabilityMeasure ν]
    (hν : ∀ φ : Test U,(∫ T,cis (T φ)∂ν)=charGaussian 0 (greenCov (points A) φ φ))
    (M : Fld U) (φ : Test U) :
    (∫ T,cis (T φ)∂ν.map (fun T=>T+M))=charGaussian (M φ) (greenCov (points A) φ φ) := by
  have hf : AEStronglyMeasurable (fun T : Fld U=>cis (T φ)) (ν.map (fun T=>T+M)) :=
    (continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable
  rw [integral_map (measurable_add_fld M).aemeasurable hf]
  change (∫ T,cis ((T+M) φ)∂ν)=_
  simp_rw [ContinuousLinearMap.add_apply,cis_add]
  rw [integral_mul_const,hν φ]
  simp only [cis,charGaussian,ofReal_zero,mul_zero,zero_sub]
  rw [←Complex.exp_add]
  congr 1
  ring

/-- The frozen conditional-character assertion determines one entire
conditional distribution, including values supported on the trace. -/
theorem greenGiven_condDistrib_full {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} (hU : ZBAdmissible U)
    {F M : Ω→Fld U} {R : Ω→H} (hF : AEMeasurable F P) (hR : Measurable R)
    {A : Ω→Set ℂ} (hA : ∀ᵐ x∂P,IsOpen (A x) ∧ A x⊆points U)
    (hG : GreenGiven P (readSigma P R) F M A) :
    ∀ᵐ x∂P, ∃ ν : Measure (Fld U), IsProbabilityMeasure ν ∧
      IsZBGFFExtOn (win (A x)) U id ν ∧
      condDistrib F R P (R x)=ν.map (fun T=>T+M x) := by
  have hC (c : CoordJ) : ∀ᵐ x∂P,
      (∫ T,cis (T (comb U c))∂condDistrib F R P (R x))=charGaussian (M x (comb U c)) (greenCov (A x) (comb U c) (comb U c)) :=
    (condExp_readSigma_condDistrib hR hF (continuous_cis.measurable.comp (measurable_distOn_apply _))
      (fun _=>(norm_cis _).le)).symm.trans (hG.2.2 _)
  filter_upwards [hA,ae_all_iff.2 hC] with x hx hy
  have hWin : points (win (A x))=A x := hx.1.interior_eq
  have hAU : win (A x)≤U := by intro z hz;exact hx.2 (interior_subset hz)
  obtain ⟨ν,hν,hZ,hChar⟩ := exists_ambient_zb_law hU hAU
  letI := hν
  haveI : IsProbabilityMeasure (ν.map (fun T=>T+M x)) := inferInstance
  refine ⟨ν,hν,hZ,?_⟩
  apply fld_measure_eq_of_comb_char
  intro c
  rw [hy c,ambient_shift_char hChar, hWin]

end IGBlueprint.Lib.N22_1
