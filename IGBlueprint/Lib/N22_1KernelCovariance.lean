import IGBlueprint.Lib.N22_1PlaneTwistStopped
import IGBlueprint.Lib.N22_1CenterMoments
import IGBlueprint.Lib.N21_2KernelMean

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3

/-- The variance of a real Gaussian field evaluation is a measurable
function of its actual conditional kernel. -/
def kernelEvalVar {H : Type} [MeasurableSpace H] {U : Window}
    (K : Kernel H (Fld U)) (M : H→Fld U) (φ : Test U) (z : H) : ℝ :=
  (∫ g,(g φ)^2∂K z)-(M z φ)^2

theorem measurable_kernelEvalVar {H : Type} [MeasurableSpace H] {U : Window}
    (K : Kernel H (Fld U)) [IsMarkovKernel K] {M : H→Fld U} (hM : Measurable M) (φ : Test U) :
    Measurable (kernelEvalVar K M φ) := by
  have h := ((measurable_distOn_apply φ).pow_const 2).stronglyMeasurable.integral_kernel (κ:=K)
  exact h.measurable.sub (((measurable_distOn_apply φ).comp hM).pow_const 2)

theorem kernelEvalVar_eq {H : Type} [MeasurableSpace H] {U : Window}
    (K : Kernel H (Fld U)) {M : H→Fld U} (φ : Test U) (z : H) {v : ℝ} (hv : 0≤v)
    (h : (K z).map (fun g=>g φ)=gaussianReal (M z φ) v.toNNReal) :
    kernelEvalVar K M φ z=v := by
  unfold kernelEvalVar
  rw [←integral_map (measurable_distOn_apply φ).aemeasurable
    (show AEStronglyMeasurable (fun y : ℝ=>y^2) _ from (continuous_id.pow 2).aestronglyMeasurable),h,
    gaussian_second_moment,Real.coe_toNNReal _ hv]
  ring

/-- Polarization reads the mixed covariance from three scalar
conditional evaluation laws. -/
def kernelEvalCov {H : Type} [MeasurableSpace H] {U : Window}
    (K : Kernel H (Fld U)) (M : H→Fld U) (φ ψ : Test U) (z : H) : ℝ :=
  (kernelEvalVar K M (φ+ψ) z-kernelEvalVar K M φ z-kernelEvalVar K M ψ z)/2

theorem measurable_kernelEvalCov {H : Type} [MeasurableSpace H] {U : Window}
    (K : Kernel H (Fld U)) [IsMarkovKernel K] {M : H→Fld U} (hM : Measurable M) (φ ψ : Test U) :
    Measurable (kernelEvalCov K M φ ψ) :=
  (((measurable_kernelEvalVar K hM (φ+ψ)).sub (measurable_kernelEvalVar K hM φ)).sub
    (measurable_kernelEvalVar K hM ψ)).div_const 2

theorem kernelEvalCov_eq_plane {H : Type} [MeasurableSpace H]
    (K : Kernel H PlaneField) {M : H→PlaneField} (z : H)
    {V : Window} (hV : ZBAdmissible V) (hVne : (points V).Nonempty) (φ ψ : PlaneTest)
    (h : ∀ ζ : PlaneTest,(K z).map (fun g=>g ζ)=gaussianReal (M z ζ)
      (greenCov (points V) ζ ζ).toNNReal) :
    kernelEvalCov K M φ ψ z=greenCov (points V) φ ψ := by
  have hpos (ζ : PlaneTest) : 0≤greenCov (points V) ζ ζ := by
    rw [plane_ambient_cov_eq_inner hV]
    exact real_inner_self_nonneg
  unfold kernelEvalCov
  rw [kernelEvalVar_eq K (φ+ψ) z (hpos _) (h _),kernelEvalVar_eq K φ z (hpos _) (h _),
    kernelEvalVar_eq K ψ z (hpos _) (h _)]
  have he := plane_cov_linear_combination hV hVne φ ψ 1 1
  simp only [one_smul,one_pow,one_mul,mul_one] at he
  rw [he]
  ring

end IGBlueprint.Lib.N22_1
