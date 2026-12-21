import IGBlueprint.Lib.N22_1PlaneAmbientEnergy
import IGBlueprint.Lib.N22_1CollarApprox
import Mathlib.Analysis.InnerProductSpace.Adjoint
import IGBlueprint.Lib.N22_1PlaneAmbientTransport
import IGBlueprint.Lib.N22_1PlaneAmbientIso
set_option autoImplicit false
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
    rw [real_inner_comm (inclEnergy hAV u) _,real_inner_comm u _]
    exact plane_ambient_inner_incl hV hAV hAne ψ u
  have he : inclEnergy (hBA.trans hAV) w=inclEnergy hAV (inclEnergy hBA w) := by
    refine (denseRange_gradLin B).induction_on w
      (isClosed_eq (inclEnergy (hBA.trans hAV)).continuous ((inclEnergy hAV).continuous.comp (inclEnergy hBA).continuous)) ?_
    intro f
    rw [inclEnergy_gradLin,inclEnergy_gradLin,inclEnergy_gradLin]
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
  simp_rw [hAdj,hI] at h
  exact h

end IGBlueprint.Lib.N22_1
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier

/-- A retained test and two nested surviving Greenian domains share
one sequence of collar predictors and one residual energy magnitude. -/
theorem ambient_common_projection {V D A Y : Window}
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hAne : (points A).Nonempty) (hAD : A≤D) (hYA : Y≤A)
    {B C : Set ℂ} (hBA : B⊆points A) (hBC : Disjoint B C)
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hvalψ : ∀ z,|ψ z|≤1) (hvalθ : ∀ z,|θ z|≤1)
    (hψB : tsupport ψ⊆B) (hθC : tsupport θ⊆C)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆points Y)
    (φ : PlaneTest) (hφC : Disjoint (tsupport φ) C) :
    ∃ (χ : ℕ→Test Y) (v : gradClosure V (zeroSpace V)) (w : gradClosure D (zeroSpace D)),
      v∈collarNull V (points Y) ∧ w∈collarNull D (points Y) ∧ w∈supportedEnergy D B ∧ ‖v‖=‖w‖ ∧
      Tendsto (fun n=>ambientVector V (testIncl Y ⊤ (χ n))) atTop (𝓝 (ambientVector V φ-v)) ∧
      Tendsto (fun n=>ambientVector D (testIncl Y ⊤ (χ n))) atTop (𝓝 (ambientVector D φ-w)) := by
  let S := collarNull A (points Y) ⊓ supportedEnergy A B
  let T := collarNull V (points Y)
  let W := collarNull D (points Y)
  letI : CompleteSpace ↥S := (isClosed_collarNull A (points Y) |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  letI : CompleteSpace ↥T := (isClosed_collarNull V (points Y)).completeSpace_coe
  letI : CompleteSpace ↥W := (isClosed_collarNull D (points Y)).completeSpace_coe
  have hD := zbAdmissible_mono hDV hV
  have hDne := hAne.mono hAD
  let u := S.starProjection (ambientVector A φ)
  let v := T.starProjection (ambientVector V φ)
  let w := W.starProjection (ambientVector D φ)
  have hv : v=inclEnergy (hAD.trans hDV) u :=
    plane_ambient_collar_residual_transport hV hVne hAne (hAD.trans hDV)
      hBA hYA hBC hψ hθ hψK hθK zero_le_one zero_le_one hvalψ hvalθ hψB hθC hcut φ hφC
  have hw : w=inclEnergy hAD u :=
    plane_ambient_collar_residual_transport hD hDne hAne hAD
      hBA hYA hBC hψ hθ hψK hθK zero_le_one zero_le_one hvalψ hvalθ hψB hθC hcut φ hφC
  have hn : ‖v‖=‖w‖ := by rw [hv,hw,LinearIsometry.norm_map,LinearIsometry.norm_map]
  have hvT := T.starProjection_apply_mem (ambientVector V φ)
  have hwW := W.starProjection_apply_mem (ambientVector D φ)
  have hwB : w∈supportedEnergy D B := by
    rw [hw]
    have hu := (S.starProjection_apply_mem (ambientVector A φ)).2
    -- Smooth generators supported in B transport into the same supported
    -- closed subspace of D.
    have hclosed : IsClosed {x : gradClosure A (zeroSpace A)|inclEnergy hAD x∈supportedEnergy D B} :=
      (Submodule.isClosed_topologicalClosure _).preimage (inclEnergy hAD).continuous
    apply closure_minimal _ hclosed hu
    rintro _ ⟨g,hg,rfl⟩
    change g.1∈zeroSpace ((A:Set ℂ)∩B) at hg
    change inclEnergy hAD (gradLin A g)∈supportedEnergy D B
    rw [inclEnergy_gradLin]
    apply Submodule.le_topologicalClosure
    refine ⟨inclEnergyTest hAD g,?_,rfl⟩
    exact ⟨hg.1,hg.2.1,hg.2.2.trans (inter_subset_inter_left _ hAD)⟩
  have hp : ambientVector V φ-v∈Tᗮ := T.sub_starProjection_mem_orthogonal _
  obtain ⟨χ,hχ⟩ := exists_collar_approx hVne hV (hYA.trans (hAD.trans hDV)) hp
  have hχ' : Tendsto (fun n=>ambientVector V (testIncl Y ⊤ (χ n))) atTop (𝓝 (ambientVector V φ-v)) := by
    have he (n : ℕ) : testIncl Y ⊤ (χ n)=testIncl V ⊤ (testIncl Y V (χ n)) := by
      ext z
      rw [coe_testIncl le_top,coe_testIncl le_top,coe_testIncl (hYA.trans (hAD.trans hDV))]
    simp_rw [he,plane_ambientVector_incl hV]
    exact hχ
  refine ⟨χ,v,w,hvT,hwW,hwB,hn,hχ',?_⟩
  -- The adjoint of inclusion sends the larger prediction to the smaller.
  rw [hv] at hχ'
  rw [hw]
  exact ambient_predictor_to_subdomain hV hDV hDne hAD φ (fun n=>testIncl Y ⊤ (χ n)) u hχ'

end IGBlueprint.Lib.N22_1
