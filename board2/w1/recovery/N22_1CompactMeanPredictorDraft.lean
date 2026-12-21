import IGBlueprint.Lib.N22_1HarmonicPredictor
import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N22_1CutCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier

/-- A proper harmonic mean has the same predictor limit as its test
value whenever the residual energy stays inside the open harmonic region. -/
theorem compact_mean_predictor_limit {U V O : Window} (hU : ZBAdmissible U)
    (hVU : V≤U) (hVne : (points V).Nonempty)
    {m f : ℂ→ℝ} (hf : f∈zeroSpace V) (hfm : EqOn f m (points O))
    {B N : Set ℂ} (hN : IsOpen N) (hm : Harmonic N f) (hBN : B⊆N)
    (φ : Test U) (hφ : tsupport φ⊆points O)
    (χ : ℕ→Test U) (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure V (zeroSpace V)} (hw : w∈supportedEnergy V B)
    (hχ : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-w))) :
    Tendsto (fun n=>against m (χ n)) atTop (𝓝 (against m φ)) := by
  let F : zsSub V := ⟨f,hf⟩
  let S := testIncl V U (cmTestOn F)
  have hS : (S:ℂ→ℝ)=negLap f := by
    funext z
    rw [coe_testIncl hVU,cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (F.2.1.of_le (by simp))]
    rfl
  have hSzero : Disjoint (tsupport S) B := by
    apply Set.disjoint_left.2
    intro z hz hzb
    obtain ⟨y,hy,hys⟩ := mem_closure_iff_nhds.1 hz _ (hN.mem_nhds (hBN hzb))
    apply hys
    have hH := hm y hy
    rw [show S y=negLap f y from congrFun hS y,negLap_eq_at hH.1,hH.2.eq_of_nhds]
    simp
  have hG := grounded_predictor_limit hU hVU hVne S φ hSzero χ hw hχ
  have he (ψ : Test U) (hψ : tsupport ψ⊆points O) : greenCov (points V) S ψ=against m ψ := by
    rw [hS,show f=F.1 from rfl,ambient_green_laplacian hU hVU F ψ]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change f z*ψ z=m z*ψ z
      by_cases hz : z∈points O
      · rw [hfm z hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hψ h)),mul_zero,mul_zero]
  rw [he φ hφ] at hG
  exact hG.congr' (Eventually.of_forall fun n=>he (χ n) (hχO n))

end IGBlueprint.Lib.N22_1
