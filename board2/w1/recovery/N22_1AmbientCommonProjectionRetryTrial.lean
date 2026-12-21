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
    calc
      ⟪inclEnergy hAV u,ambientVector V ψ⟫=⟪ambientVector V ψ,inclEnergy hAV u⟫ := real_inner_comm _ _
      _=⟪ambientVector A ψ,u⟫ := plane_ambient_inner_incl hV hAV hAne ψ u
      _=⟪u,ambientVector A ψ⟫ := real_inner_comm _ _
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

section
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov SupercriticalConformalCovariance.Markov N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2EnergyDistribution
theorem plane_ambient_collar_residual_transport_of_intersect {V A : Opens ℂ}
    (hV : ZBAdmissible V) (hVne : (V:Set ℂ).Nonempty)
    (hAne : (A:Set ℂ).Nonempty) (hAV : A≤V) {B C Y : Set ℂ}
    (hBA : (V:Set ℂ)∩B⊆(A:Set ℂ)) (hYA : Y⊆(A:Set ℂ)) (hBC : Disjoint B C)
    {ψ θ : ℂ→ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    {P Q : ℝ} (hP : 0≤P) (hQ : 0≤Q) (hvalψ : ∀ z,|ψ z|≤P) (hvalθ : ∀ z,|θ z|≤Q)
    (hψB : tsupport ψ⊆B) (hθC : tsupport θ⊆C) (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    (φ : PlaneTest) (hφC : Disjoint (tsupport φ) C) :
    let S := collarNull A Y ⊓ supportedEnergy A B
    let T := collarNull V Y
    letI : CompleteSpace ↥S := (isClosed_collarNull A Y |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
    letI : CompleteSpace ↥T := (isClosed_collarNull V Y).completeSpace_coe
    T.starProjection (ambientVector V φ)=inclEnergy hAV (S.starProjection (ambientVector A φ)) := by
  intro S T
  letI : CompleteSpace ↥S := (isClosed_collarNull A Y |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  letI : CompleteSpace ↥T := (isClosed_collarNull V Y).completeSpace_coe
  have hSA (v : gradClosure A (zeroSpace A)) : v∈supportedEnergy A B ↔ inclEnergy hAV v∈supportedEnergy V B := by
    let R (W : Opens ℂ) := ((zsSub ((W:Set ℂ)∩B)).comap (zsSub W).subtype).map (gradLin W)
    have hRA : (inclEnergy hAV).toLinearMap '' (R A:Set _)=R V := by
      ext w
      constructor
      · rintro ⟨v,⟨f,hf,rfl⟩,rfl⟩
        change f.1∈zeroSpace ((A:Set ℂ)∩B) at hf
        refine ⟨inclEnergyTest hAV f,?_,(inclEnergy_gradLin hAV f).symm⟩
        exact ⟨hf.1,hf.2.1,hf.2.2.trans (inter_subset_inter_left _ hAV)⟩
      · rintro ⟨f,hf,rfl⟩
        change f.1∈zeroSpace ((V:Set ℂ)∩B) at hf
        let g : zsSub A := ⟨f.1,hf.1,hf.2.1,hf.2.2.trans hBA⟩
        refine ⟨gradLin A g,⟨g,?_,rfl⟩,?_⟩
        · exact ⟨hf.1,hf.2.1,hf.2.2.trans (by intro z hz;exact ⟨hBA hz,hz.2⟩)⟩
        · rw [LinearIsometry.coe_toLinearMap,inclEnergy_gradLin];rfl
    change v∈closure (R A:Set _) ↔ inclEnergy hAV v∈closure (R V:Set _)
    rw [←hRA]
    change v∈closure (R A:Set _) ↔ inclEnergy hAV v∈closure (Set.image (⇑(inclEnergy hAV)) (R A:Set _))
    rw [(inclEnergy hAV).isometry.isClosedEmbedding.closure_image_eq]
    exact ⟨fun hv=>⟨v,hv,rfl⟩,fun ⟨w,hw,he⟩=>(inclEnergy hAV).injective he ▸ hw⟩
  have hNull (v : gradClosure A (zeroSpace A)) : v∈collarNull A Y ↔ inclEnergy hAV v∈collarNull V Y := by
    rw [mem_collarNull,mem_collarNull]
    constructor
    · intro h φ hφ
      rw [inner_inclEnergy_local hVne hV hAne hAV φ (hφ.trans hYA)]
      exact h _ hφ
    · intro h φ hφ
      let χ : TestOn V := ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hAV⟩
      have hχ := h χ hφ
      rw [inner_inclEnergy_local hVne hV hAne hAV χ φ.tsupport_subset] at hχ
      exact hχ
  refine projection_transport (inclEnergy hAV) S T (fun x=>plane_ambient_inner_incl hV hAV hAne φ x) ?_ ?_
  · intro x hx
    exact (hNull x).1 hx.1
  · intro y hy
    obtain ⟨v₁,hv₁,v₂,hv₂,he,hEyes⟩ := energy_split_of_collar hVne hV hψ hθ hψK hθK hP hQ hvalψ hvalθ hψB hθC hcut ((mem_collarNull).1 hy)
    have hr : v₁∈LinearMap.range (inclEnergy hAV).toLinearMap := by
      rw [←supportedEnergy_eq_range hAV]
      exact Submodule.topologicalClosure_mono (by rintro _ ⟨f,hf,rfl⟩;exact ⟨f,⟨hf.1,hf.2.1,hf.2.2.trans hBA⟩,rfl⟩) hv₁
    obtain ⟨x,rfl⟩ := hr
    have hx : x∈S := ⟨(hNull x).2 ((mem_collarNull).2 fun χ hχ=>(hEyes χ hχ).1),(hSA x).2 hv₁⟩
    refine ⟨x,hx,v₂,he,plane_ambient_inner_supported_zero hV hVne φ hφC hv₂,?_⟩
    intro w
    exact (Submodule.mem_orthogonal' _ _).1 (supportedEnergy_orthogonal hBC ((hSA w.1).1 w.2.2)) v₂ hv₂
end IGBlueprint.Lib.N22_1
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier

/-- A retained test and two nested surviving Greenian domains share
one sequence of collar predictors and one residual energy magnitude. -/
theorem ambient_common_projection {V D A Y : Window}
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hAne : (points A).Nonempty) (hAD : A≤D) (hYA : Y≤A)
    {B C : Set ℂ} (hBA : points V∩B⊆points A) (hBC : Disjoint B C)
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
    plane_ambient_collar_residual_transport_of_intersect hV hVne hAne (hAD.trans hDV)
      hBA hYA hBC hψ hθ hψK hθK zero_le_one zero_le_one hvalψ hvalθ hψB hθC hcut φ hφC
  have hw : w=inclEnergy hAD u :=
    plane_ambient_collar_residual_transport_of_intersect hD hDne hAne hAD
      ((inter_subset_inter_left _ hDV).trans hBA) hYA hBC hψ hθ hψK hθK zero_le_one zero_le_one hvalψ hvalθ hψB hθC hcut φ hφC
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
