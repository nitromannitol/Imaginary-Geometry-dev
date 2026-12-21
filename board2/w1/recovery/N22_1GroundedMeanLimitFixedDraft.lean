import IGBlueprint.Lib.N22_1GroundedCorrectionLimit
import IGBlueprint.Lib.N22_1GroundedPredictor

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- The full grounded mean difference has the same limit along the
common collar predictors as on the retained test. The compact
correction and Green source both vanish against the residual. -/
theorem grounded_mean_difference_predictor {e : PlaneRay} {U V O : Window}
    (p : Seed) (s : ℝ) (hUne : (points U).Nonempty)
    (hU : ZBAdmissible U) (hOU : insideCompactly O U)
    (hK : IsClosed (e.trace s)) (hKO : e.trace s⊆points O)
    (hVU : V≤U) (hV : points V=points U\e.trace s) (hVne : (points V).Nonempty)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1)
    {MW : PlaneField} {MP : Fld U} (S : Test U)
    (hMean : MP=restrictField U MW+
      regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
      ambientCovDist hUne hU hVU S)
    {B N : Set ℂ} (hN : IsOpen N) (hBN : B⊆points O∩N)
    (hH : Harmonic N (fun z=>(1-ψ z)*(m z-e.mean p s z)))
    (hS : Disjoint (tsupport S) B)
    (φ : Test U) (hφ : tsupport φ⊆points O)
    (χ : ℕ→Test U) (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure V (zeroSpace V)} (hw : w∈supportedEnergy V B)
    (hχ : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-w))) :
    Tendsto (fun n=>MP (χ n)-MW (testIncl U ⊤ (χ n))) atTop
      (𝓝 (MP φ-MW (testIncl U ⊤ φ))) := by
  let d (z : ℂ) := (1-ψ z)*(m z-e.mean p s z)
  have hd : ContinuousOn d (points U) := fun z hz=>
    ((grounded_correction_smooth p s hm hb hψ z hz).continuousAt).continuousWithinAt
  have hdl := hd.locallyIntegrableOn (μ:=volume) U.isOpen.measurableSet
  have he (ξ : Test U) : MP ξ-MW (testIncl U ⊤ ξ)=against d ξ+greenCov (points V) S ξ := by
    rw [hMean]
    change restrictField U MW ξ+regular U d ξ+ambientCovDist hUne hU hVU S ξ-
      MW (testIncl U ⊤ ξ)=_
    rw [restrictField_eq le_top,restrictDist_apply,regular_apply hdl,
      ambientCovDist_apply hUne hU hVU S ξ]
    unfold against
    rw [←hV]
    change _ + _ + greenCov (points V) S ξ - _ = _
    ring
  have hD := grounded_correction_predictor_limit p s hU hOU hK hKO hm hb hψ V hV hVne
    hN hBN hH φ hφ χ hχO hw hχ
  have hS' := grounded_predictor_limit hU hVU hVne S φ hS χ hw hχ
  have h := hD.add hS'
  rw [←he φ] at h
  exact h.congr fun n=>(he (χ n)).symm

end IGBlueprint.Lib.N22_1
