import IGBlueprint.Lib.N22_1GreenOfGiven
import IGBlueprint.Lib.N22_1PlaneTwistStopped
import IGBlueprint.Lib.N22_1KernelCovariance
import IGBlueprint.Lib.N21_3Lim

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

/-- Read a mixed conditional covariance on a common conull set
from just the three scalar evaluations needed for polarization. -/
theorem kernel_evalCov_ae {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {A : Ω→H} (K : Kernel H PlaneField)
    (M : H→PlaneField) (V : Ω→Window)
    (hV : ∀ᵐ x∂P,ZBAdmissible (V x) ∧ (points (V x)).Nonempty)
    (hChar : ∀ ζ : PlaneTest,∀ᵐ x∂P,(K (A x)).map (fun g=>g ζ)=
      gaussianReal (M (A x) ζ) (greenCov (points (V x)) ζ ζ).toNNReal)
    (φ ψ : PlaneTest) :
    ∀ᵐ x∂P,kernelEvalCov K M φ ψ (A x)=greenCov (points (V x)) φ ψ := by
  filter_upwards [hV,hChar φ,hChar ψ,hChar (φ+ψ)] with x hx hφ hψ hsum
  have hPos (ζ : PlaneTest) : 0≤greenCov (points (V x)) ζ ζ := by
    rw [plane_ambient_cov_eq_inner hx.1]
    exact real_inner_self_nonneg
  unfold kernelEvalCov
  rw [kernelEvalVar_eq _ _ _ (hPos _) hsum,kernelEvalVar_eq _ _ _ (hPos _) hφ,
    kernelEvalVar_eq _ _ _ (hPos _) hψ]
  have h := plane_cov_linear_combination hx.1 hx.2 φ ψ 1 1
  simp only [one_smul,one_pow,one_mul,mul_one] at h
  rw [h]
  ring

/-- The full conditional Gaussian twist has Borel readers for its
characteristic factor and mixed covariance on the marked observation. -/
theorem plane_twist_readers {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→H} (hA : Measurable A)
    {F : Ω→PlaneField} (hF : Measurable F)
    (K : Kernel H PlaneField) [IsMarkovKernel K] (hGiven : Given P A F K)
    {M : H→PlaneField} (hM : Measurable M) (V : Ω→Window)
    (hV : ∀ᵐ x∂P,ZBAdmissible (V x) ∧ (points (V x)).Nonempty)
    (hChar : ∀ ζ : PlaneTest,∀ᵐ x∂P,(K (A x)).map (fun g=>g ζ)=
      gaussianReal (M (A x) ζ) (greenCov (points (V x)) ζ ζ).toNNReal)
    (φ α : PlaneTest) (hφ : Integrable (fun x=>F x φ) P) (a : ℝ) :
    let z (x : H) := charGaussian (a*M x α) (a^2*kernelEvalCov K M α α x)
    let c (x : H) := a*kernelEvalCov K M φ α x
    Measurable z ∧ Measurable c ∧
      (∀ᵐ x∂P,z (A x)=charGaussian (a*M (A x) α) (a^2*greenCov (points (V x)) α α)) ∧
      (∀ᵐ x∂P,c (A x)=a*greenCov (points (V x)) φ α) ∧
      P[fun x=>cis (a*F x α)*(I*(F x φ:ℂ))|readSigma P A]=ᵐ[P]
        fun x=>z (A x)*(I*(M (A x) φ:ℂ)-(c (A x):ℂ)) := by
  intro z c
  have hz : Measurable z := continuous_charGaussian.measurable.comp
    ((((measurable_distOn_apply α).comp hM).const_mul a).prodMk
      ((measurable_kernelEvalCov K hM α α).const_mul (a^2)))
  have hc : Measurable c := (measurable_kernelEvalCov K hM φ α).const_mul a
  have hza : ∀ᵐ x∂P,z (A x)=charGaussian (a*M (A x) α) (a^2*greenCov (points (V x)) α α) := by
    filter_upwards [kernel_evalCov_ae K M V hV hChar α α] with x hx
    dsimp [z]
    rw [hx]
  have hca : ∀ᵐ x∂P,c (A x)=a*greenCov (points (V x)) φ α := by
    filter_upwards [kernel_evalCov_ae K M V hV hChar φ α] with x hx
    dsimp [c]
    rw [hx]
  refine ⟨hz,hc,hza,hca,?_⟩
  have hPos (ζ : PlaneTest) : ∀ᵐ x∂P,0≤greenCov (points (V x)) ζ ζ := by
    filter_upwards [hV] with x hx
    rw [plane_ambient_cov_eq_inner hx.1]
    exact real_inner_self_nonneg
  have hGreen := greenGiven_of_gaussian_given hGiven hM hChar hPos
  refine (plane_twisted_mean_stopped (readSigma_le P A) hF V hV hGreen φ α hφ a).trans ?_
  filter_upwards [hza,hca] with x hx hy
  rw [hx,hy]
  rfl

end IGBlueprint.Lib.N22_1
