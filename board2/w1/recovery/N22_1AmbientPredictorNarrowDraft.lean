import IGBlueprint.Lib.N22_1PlaneAmbientEnergy
import IGBlueprint.Lib.N22_1CollarApprox
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2MultiplierRiesz

/-- The adjoint of the completed energy inclusion reads the exact
ambient test vector in the smaller surviving domain. -/
theorem ambient_predictor_to_subdomain {V A B : Window} (hV : ZBAdmissible V)
    (hAV : A≤V) (hAne : (points A).Nonempty) (hBA : B≤A)
    (φ : PlaneTest) (χ : ℕ→PlaneTest)
    (w : gradClosure B (zeroSpace B))
    (hLim : Tendsto (fun n=>ambientVector V (χ n)) atTop
      (𝓝 (ambientVector V φ-inclEnergy (hBA.trans hAV) w))) :
    Tendsto (fun n=>ambientVector A (χ n)) atTop
      (𝓝 (ambientVector A φ-inclEnergy hBA w)) := by
  let I := (inclEnergy hAV).toContinuousLinearMap
  have hAdj (ψ : PlaneTest) : I.adjoint (ambientVector V ψ)=ambientVector A ψ := by
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪inclEnergy hAV u,ambientVector V ψ⟫=⟪u,ambientVector A ψ⟫
    calc
      ⟪inclEnergy hAV u,ambientVector V ψ⟫=⟪ambientVector V ψ,inclEnergy hAV u⟫ := real_inner_comm _ _
      _=⟪ambientVector A ψ,u⟫ := plane_ambient_inner_incl hV hAV hAne ψ u
      _=⟪u,ambientVector A ψ⟫ := real_inner_comm _ _
  have he : inclEnergy (hBA.trans hAV) w=inclEnergy hAV (inclEnergy hBA w) := by
    refine (denseRange_gradLin B).induction_on w
      (isClosed_eq (inclEnergy (hBA.trans hAV)).continuous ((inclEnergy hAV).continuous.comp (inclEnergy hBA).continuous)) ?_
    intro f
    rw [inclEnergy_gradLin (hBA.trans hAV) f,inclEnergy_gradLin hBA f,inclEnergy_gradLin hAV (inclEnergyTest hBA f)]
    rfl
  have hI : I.adjoint (inclEnergy (hBA.trans hAV) w)=inclEnergy hBA w := by
    rw [he]
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inclEnergy hAV).inner_map_map u (inclEnergy hBA w)
  have h := (I.adjoint.continuous.tendsto _).comp hLim
  change Tendsto (fun n=>I.adjoint (ambientVector V (χ n))) atTop
    (𝓝 (I.adjoint (ambientVector V φ-inclEnergy (hBA.trans hAV) w))) at h
  simp only [map_sub] at h
  have hfun : (fun n=>I.adjoint (ambientVector V (χ n)))=(fun n=>ambientVector A (χ n)) := funext fun n=>hAdj (χ n)
  rw [hfun,hAdj φ,hI] at h
  exact h

end IGBlueprint.Lib.N22_1
