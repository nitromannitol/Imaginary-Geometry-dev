import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import SupercriticalConformalCovariance.Markov.GeneralLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 N21_2 LQGMetric InteractingSLE.GFF

/-- Any complete Gaussian kernel on a geometrically admissible plane
complement equals the intrinsic zero extension translated by its full
distributional mean. -/
theorem plane_gaussian_law_eq_of_comb {V : Window} (hV : ZBAdmissible V)
    {K : Measure PlaneField} [IsProbabilityMeasure K] (M : PlaneField)
    (hK : ∀ c : CoordJ, K.map (fun T=>T (comb ⊤ c))=gaussianReal (M (comb ⊤ c)) (greenCov (points V) (comb ⊤ c) (comb ⊤ c)).toNNReal) :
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
  have he := hK c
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
