import IGBlueprint.Lib.N22_1PlaneAmbientTransportGeneral
import IGBlueprint.Lib.N22_1PlaneAmbientIso
import IGBlueprint.Lib.N22_1CollarApprox
import IGBlueprint.Lib.N22_1AmbientPredictor

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier

/-- Supported completed energy transports under a domain inclusion. -/
theorem inclEnergy_supported {A D : Window} (hAD : A≤D) {B : Set ℂ}
    {u : gradClosure A (zeroSpace A)} (hu : u∈supportedEnergy A B) :
    inclEnergy hAD u∈supportedEnergy D B := by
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

/-- Approximate a predictor of an ambient test by genuine collar tests. -/
theorem ambient_collar_approx_plane {V Y : Window} (hV : ZBAdmissible V)
    (hVne : (points V).Nonempty) (hYV : Y≤V) (f : gradClosure V (zeroSpace V))
    (hf : f∈(collarNull V (points Y))ᗮ) :
    ∃ χ : ℕ→Test Y,Tendsto (fun n=>ambientVector V (testIncl Y ⊤ (χ n))) atTop (𝓝 f) := by
  obtain ⟨χ,hχ⟩ := exists_collar_approx hVne hV hYV hf
  refine ⟨χ,?_⟩
  have he (n : ℕ) : testIncl Y ⊤ (χ n)=testIncl V ⊤ (testIncl Y V (χ n)) := by
    ext z
    rw [coe_testIncl le_top,coe_testIncl le_top,coe_testIncl hYV]
  refine hχ.congr fun n=>?_
  rw [he n,plane_ambientVector_incl hV]
  
/-- A retained test and two nested surviving Greenian domains share
one sequence of collar predictors and one residual energy magnitude. -/
theorem ambient_common_residuals {V D A Y : Window}
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hAne : (points A).Nonempty) (hAD : A≤D) (hYA : Y≤A)
    {B C : Set ℂ} (hBA : points V∩B⊆points A) (hBC : Disjoint B C)
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hvalψ : ∀ z,|ψ z|≤1) (hvalθ : ∀ z,|θ z|≤1)
    (hψB : tsupport ψ⊆B) (hθC : tsupport θ⊆C)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆points Y)
    (φ : PlaneTest) (hφC : Disjoint (tsupport φ) C) :
    ∃ u : gradClosure A (zeroSpace A),
      inclEnergy (hAD.trans hDV) u∈collarNull V (points Y) ∧
      inclEnergy hAD u∈collarNull D (points Y) ∧
      inclEnergy hAD u∈supportedEnergy D B ∧
      ambientVector V φ-inclEnergy (hAD.trans hDV) u∈(collarNull V (points Y))ᗮ := by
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
  have hvT := T.starProjection_apply_mem (ambientVector V φ)
  have hwW := W.starProjection_apply_mem (ambientVector D φ)
  have hwB : w∈supportedEnergy D B := by
    rw [hw]
    have hu := (S.starProjection_apply_mem (ambientVector A φ)).2
    exact inclEnergy_supported hAD hu
  have hp : ambientVector V φ-v∈Tᗮ := T.sub_starProjection_mem_orthogonal _
  exact ⟨u,hv ▸ hvT,hw ▸ hwW,hw ▸ hwB,hv ▸ hp⟩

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
  obtain ⟨u,hv,hw,hwB,hp⟩ := ambient_common_residuals hV hVne hDV hAne hAD hYA
    hBA hBC hψ hθ hψK hθK hvalψ hvalθ hψB hθC hcut φ hφC
  obtain ⟨χ,hχ⟩ := ambient_collar_approx_plane hV hVne (hYA.trans (hAD.trans hDV)) _ hp
  have hn : ‖inclEnergy (hAD.trans hDV) u‖=‖inclEnergy hAD u‖ :=
    ((inclEnergy (hAD.trans hDV)).norm_map u).trans ((inclEnergy hAD).norm_map u).symm
  exact ⟨χ,_,_,hv,hw,hwB,hn,hχ,
    ambient_predictor_to_subdomain hV hDV (hAne.mono hAD) hAD φ
      (fun n=>testIncl Y ⊤ (χ n)) u hχ⟩

end IGBlueprint.Lib.N22_1
