import IGBlueprint.Lib.N22_1AmbientGaussian
import SupercriticalConformalCovariance.Markov.GeneralLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 N21_2 LQGMetric InteractingSLE.GFF

/-- Every Greenian plane complement has its intrinsic full ambient
zero-extended Gaussian law, including evaluations through the trace. -/
theorem exists_plane_ambient_zb_law {V : Window} (hV : ZBAdmissible V) :
    ∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧
      IsZBGFFExtOn V ⊤ id ν ∧
      ∀ φ : PlaneTest,(∫ T,cis (T φ)∂ν)=charGaussian 0 (greenCov (points V) φ φ) := by
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  obtain ⟨Z,M,hZm,hZae,hZsupp,hZg,hMm,hMh,hInd⟩ :=
    SupercriticalConformalCovariance.Markov.exists_joint_markov_general hh hV
  have hExt := SupercriticalConformalCovariance.Markov.isZBExtField_general hh hV hZm hZae
  have hZ : IsZBGFFExtOn V ⊤ Z P := ⟨hZm,hExt.gaussian,hExt.centered,hExt.covariance_eq⟩
  let ν := P.map Z
  letI : IsProbabilityMeasure ν := inferInstance
  have hν : IsZBGFFExtOn V ⊤ id ν :=
    IsZBGFFExtOn.of_map_eq hZm measurable_id (by rw [Measure.map_id]) measurable_id hZ
  refine ⟨ν,inferInstance,hν,?_⟩
  intro φ
  have hφ := hν.gaussian.hasGaussianLaw_eval φ
  have hi := integral_exp_I_mul_of_hasGaussianLaw hφ (hν.centered φ)
  rw [←covariance_self hφ.aemeasurable,hν.covariance_eq'] at hi
  have he : (fun T : PlaneField=>cis (T φ))=fun T=>cexp (I*(T φ:ℂ)) := by
    funext T;unfold cis;rw [mul_comm]
  change (∫ T : PlaneField,cexp (I*(T φ:ℂ))∂ν)=_ at hi
  rw [he,hi]
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  dsimp [points]
  ring

/-- Any complete Gaussian kernel on a geometrically admissible plane
complement equals the intrinsic zero extension translated by its full
distributional mean. -/
theorem plane_gaussian_law_eq {V : Window} (hV : ZBAdmissible V)
    {K : Measure PlaneField} [IsProbabilityMeasure K] (M : PlaneField)
    (hK : ∀ φ : PlaneTest,K.map (fun T=>T φ)=gaussianReal (M φ) (greenCov (points V) φ φ).toNNReal) :
    ∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧ IsZBGFFExtOn V ⊤ id ν ∧
      K=ν.map (fun T=>T+M) := by
  obtain ⟨ν,hν,hZ,hChar⟩ := exists_plane_ambient_zb_law hV
  letI := hν
  haveI : IsProbabilityMeasure (ν.map (fun T=>T+M)) := inferInstance
  refine ⟨ν,hν,hZ,?_⟩
  apply fld_measure_eq_of_comb_char
  intro c
  let φ := comb (⊤:Window) c
  change (∫ T,cis (T φ)∂K)=_
  rw [ambient_shift_char hChar]
  have he := hK φ
  have hCov : 0≤greenCov (points V) φ φ := by
    change 0≤QuantumZipper.zeroGFFTestCov V φ φ
    rw [←hZ.covariance_eq' φ φ]
    rw [covariance_self (hZ.gaussian.hasGaussianLaw_eval φ).aemeasurable]
    exact variance_nonneg _ _
  have hMeas : Measurable (fun T : PlaneField=>T φ) := measurable_distOn_apply φ
  rw [←integral_map hMeas.aemeasurable continuous_cis.measurable.aestronglyMeasurable,he]
  have h := charFun_gaussianReal (μ:=M φ) (v:=(greenCov (points V) φ φ).toNNReal) 1
  rw [charFun_apply_real] at h
  simp at h
  rw [max_eq_left hCov] at h
  simpa [charGaussian,cis,mul_comm Complex.I] using h

end IGBlueprint.Lib.N22_1
