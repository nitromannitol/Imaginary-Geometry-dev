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

/-- Supported energy on any open side is the image of the energy of
its intersection with the surviving domain. -/
theorem supportedEnergy_inter_range {A B : Window} :
    supportedEnergy A (points B) =
      LinearMap.range (inclEnergy (show A ⊓ B ≤ A from inf_le_left)).toLinearMap := by
  have he : (A : Set ℂ) ∩ (points B) = (A:Set ℂ) ∩ ((A ⊓ B : Window):Set ℂ) := by
    ext x
    change (x∈(A:Set ℂ) ∧ x∈(B:Set ℂ)) ↔
      (x∈(A:Set ℂ) ∧ x∈(A:Set ℂ) ∧ x∈(B:Set ℂ))
    tauto
  have h : supportedEnergy A (points B) = supportedEnergy A ((A ⊓ B : Window):Set ℂ) := by
    unfold supportedEnergy
    rw [he]
  rw [h,supportedEnergy_eq_range inf_le_left]

theorem inclEnergy_supported_open {A D B : Window} (hAD : A≤D)
    {u : gradClosure A (zeroSpace A)} (hu : u∈supportedEnergy A (points B)) :
    inclEnergy hAD u∈supportedEnergy D (points B) := by
  rw [supportedEnergy_inter_range] at hu ⊢
  obtain ⟨w,hw⟩ := hu
  change inclEnergy (show A ⊓ B ≤ A from inf_le_left) w=u at hw
  have hABDB : A ⊓ B ≤ D ⊓ B := inf_le_inf hAD le_rfl
  refine ⟨inclEnergy hABDB w,?_⟩
  rw [←hw]
  change inclEnergy (show D ⊓ B ≤ D from inf_le_left) (inclEnergy hABDB w)=
    inclEnergy hAD (inclEnergy (show A ⊓ B ≤ A from inf_le_left) w)
  refine (denseRange_gradLin (A ⊓ B)).induction_on w
    (isClosed_eq ((inclEnergy (show D ⊓ B ≤ D from inf_le_left)).continuous.comp (inclEnergy hABDB).continuous)
      ((inclEnergy hAD).continuous.comp (inclEnergy (show A ⊓ B ≤ A from inf_le_left)).continuous)) ?_
  intro f
  rw [inclEnergy_gradLin,inclEnergy_gradLin,inclEnergy_gradLin,inclEnergy_gradLin]
  rfl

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
theorem ambient_common_projection {V D A Y : Window}
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hAne : (points A).Nonempty) (hAD : A≤D) (hYA : Y≤A)
    {B : Window} {C : Set ℂ} (hBA : points V∩points B⊆points A) (hBC : Disjoint (points B) C)
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hvalψ : ∀ z,|ψ z|≤1) (hvalθ : ∀ z,|θ z|≤1)
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆C)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆points Y)
    (φ : PlaneTest) (hφC : Disjoint (tsupport φ) C) :
    ∃ (χ : ℕ→Test Y) (v : gradClosure V (zeroSpace V)) (w : gradClosure D (zeroSpace D)),
      v∈collarNull V (points Y) ∧ w∈collarNull D (points Y) ∧ w∈supportedEnergy D (points B) ∧ ‖v‖=‖w‖ ∧
      Tendsto (fun n=>ambientVector V (testIncl Y ⊤ (χ n))) atTop (𝓝 (ambientVector V φ-v)) ∧
      Tendsto (fun n=>ambientVector D (testIncl Y ⊤ (χ n))) atTop (𝓝 (ambientVector D φ-w)) := by
  let S := collarNull A (points Y) ⊓ supportedEnergy A (points B)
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
  have hwB : w∈supportedEnergy D (points B) := by
    rw [hw]
    have hu := (S.starProjection_apply_mem (ambientVector A φ)).2
    exact inclEnergy_supported_open hAD hu
  have hp : ambientVector V φ-v∈Tᗮ := T.sub_starProjection_mem_orthogonal _
  obtain ⟨χ,hχ'⟩ := ambient_collar_approx_plane hV hVne (hYA.trans (hAD.trans hDV)) _ hp
  refine ⟨χ,v,w,hvT,hwW,hwB,hn,hχ',?_⟩
  -- The adjoint of inclusion sends the larger prediction to the smaller.
  have hlim : Tendsto (fun n=>ambientVector V (testIncl Y ⊤ (χ n))) atTop
      (𝓝 (ambientVector V φ-inclEnergy (hAD.trans hDV) u)) := hv ▸ hχ'
  exact hw.symm ▸ ambient_predictor_to_subdomain hV hDV hDne hAD φ (fun n=>testIncl Y ⊤ (χ n)) u hlim

end IGBlueprint.Lib.N22_1
