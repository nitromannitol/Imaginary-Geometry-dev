import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneRange
import LQGMetric.Field.ExistGFF
import IGBlueprint.Lib.N22_1PlaneLocalProjection
import IGBlueprint.Lib.N22_1PlanePredictorPin

/-! 25.3: positivity and the plane bound for window covariances. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem planeCov_eq_logCov (φ ψ : PlaneTest) : planeCov φ ψ = logCov φ ψ := by
  unfold planeCov logCov
  exact integral_congr_ae (Eventually.of_forall fun x =>
    integral_congr_ae (Eventually.of_forall fun y => by ring))

theorem PlaneBounds {A : Window} (ha : ZBAdmissible A) (φ : PlaneTest) :
    0 ≤ greenCov (points A) φ φ ∧
      (IGBlueprint.mass φ = 0 → greenCov (points A) φ φ ≤ planeCov φ φ) := by
  have hnn : greenCov (points A) φ φ = ‖ambientVector A φ‖ ^ 2 := by
    rw [plane_ambient_cov_eq_inner ha, real_inner_self_eq_norm_sq]
  refine ⟨hnn ▸ sq_nonneg _, fun hm => ?_⟩
  obtain ⟨Ω, _, P, _, f, hf⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  set χ : TestC0 := ⟨φ, hm⟩ with hχ
  set Z := (memLp_pair hf.1 χ).toLp (pairProc f χ) with hZdef
  have hZ : ‖Z‖ ^ 2 = planeCov φ φ := by
    rw [hZdef, norm_pair_sq hf.1, planeCov_eq_logCov]
  by_cases hne : (points A).Nonempty
  swap
  · rw [hnn, eq_zero_of_empty_window hne (ambientVector A φ), norm_zero, ← hZ]
    nlinarith [sq_nonneg ‖Z‖]
  set J := (cmIso hf.1 A).toContinuousLinearMap with hJ
  have hadj : J.adjoint Z = ambientVector A φ := plane_pair_adjoint hf.1 ha hne χ
  have h1 : ‖J.adjoint Z‖ ^ 2 ≤ ‖Z‖ * ‖J.adjoint Z‖ := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [show ‖J (J.adjoint Z)‖ = ‖J.adjoint Z‖ from (cmIso hf.1 A).norm_map _]
  rw [hnn, ← hadj, ← hZ]
  nlinarith [sq_nonneg (‖Z‖ - ‖J.adjoint Z‖)]

end IGBlueprint.Lib.N25_3
