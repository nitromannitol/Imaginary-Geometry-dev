import IGBlueprint.Lib.N22_1CenterObservation
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N22_1PlaneAmbientEnergy

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- At an actual cut, the exterior unit-mass test identifies both the
absolute center mean and its affine variance, before truncation to NNReal. -/
theorem absolute_center_eval_data {p : Seed} {e : PlaneRay} {t : ℝ}
    (hg : e.geometricTo t) {M : PlaneField}
    (hM : Represents M (e.outside t) (e.mean p t))
    {B r δ : ℝ} (hB : 0<B) (hr : 0<r) (hrB : r≤B⁻¹)
    (hδ : 0<δ) (hδr : δ<r)
    (htrace : e.trace t⊆closedBall 0 B)
    (ψ : TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z) (hψ1 : ∫ z,ψ z=1)
    (hsupp : ∀ z,δ<‖z‖→ψ z=0) (hrad : ∀ (c : Circle) z,ψ (c*z)=ψ z) :
    M (planeTest ψ)=centerValue e p t ∧
      greenCov (e.outside t) (planeTest ψ) (planeTest ψ)=greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-t ∧
      0≤greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-t := by
  have hClosed := isClosed_trace _ _ hg.1 hg.2.2.1
  have hRecip := (hg.2.2.2 _ le_rfl).2.1.1
  have hm := center_mean_absolute p hB (hδr.trans_le hrB) htrace hRecip ψ hψ1 hsupp hrad hM
  have hv := center_variance hB hr hrB hδ hδr htrace hClosed hRecip ψ hψ0 hψ1 hsupp hrad
  refine ⟨hm,hv,?_⟩
  rw [←hv]
  let W : Window := ⟨e.outside t,hClosed.isOpen_compl⟩
  change 0≤greenCov (points W) (planeTest ψ) (planeTest ψ)
  rw [plane_ambient_cov_eq_inner (trace_zbAdmissible_to hg)]
  exact real_inner_self_nonneg

end IGBlueprint.Lib.N22_1
