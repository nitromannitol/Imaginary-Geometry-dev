import IGBlueprint.Lib.N22_1PlaneAmbientTransport
import IGBlueprint.Lib.N22_1PlaneAmbientEnergy

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov SupercriticalConformalCovariance.Markov N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2EnergyDistribution

/-- A retained test may cross the compact trace. Its residual is
still the same completed supported energy in the common interior. -/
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
      exact Submodule.topologicalClosure_mono (by rintro _ ⟨f,hf,rfl⟩;exact ⟨f,⟨hf.1,hf.2.1,hf.2.2.trans (fun z hz=>⟨hz.1,hBA hz⟩)⟩,rfl⟩) hv₁
    obtain ⟨x,rfl⟩ := hr
    have hx : x∈S := ⟨(hNull x).2 ((mem_collarNull).2 fun χ hχ=>(hEyes χ hχ).1),(hSA x).2 hv₁⟩
    refine ⟨x,hx,v₂,he,plane_ambient_inner_supported_zero hV hVne φ hφC hv₂,?_⟩
    intro w
    exact (Submodule.mem_orthogonal' _ _).1 (supportedEnergy_orthogonal hBC ((hSA w.1).1 w.2.2)) v₂ hv₂



end IGBlueprint.Lib.N22_1
