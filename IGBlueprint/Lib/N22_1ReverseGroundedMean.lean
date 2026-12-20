import IGBlueprint.Lib.N22_1ReverseMeanPatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- Reverse grounding preserves the arbitrary distribution on the
trace while restoring the actual full-plane bank mean and source
identity used by the seam comparison. -/
theorem exists_reverse_groundedMean {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) {m ψ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) {MP : Fld U} (hMP : e.grounded p m s MP) :
    ∃ MW : PlaneField,Represents MW (e.outside s) (e.mean p s) ∧
      ∃ S : Test U,(S:ℂ→ℝ)=e.sourceTerm p s m ψ ∧ tsupport S⊆points U\e.trace s ∧
      MP=restrictField U MW+
        regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU (A:=⟨points U\e.trace s,U.isOpen.sdiff hK⟩) sdiff_subset S := by
  have hb := hMP.1
  let A : Window := ⟨points U\e.trace s,U.isOpen.sdiff hK⟩
  have hAU : A≤U := sdiff_subset
  let d (z : ℂ) := (1-ψ z)*(m z-e.mean p s z)
  have hd : ContinuousOn d (points U) := by
    intro z hz
    by_cases he : z∈e.outside s
    · have hd1 : ContinuousAt d z :=
        (continuousAt_const.sub hψ.1.continuous.continuousAt).mul
          ((hm z hz).1.continuousAt.sub (hb.1 z he).1.continuousAt)
      exact hd1.continuousWithinAt
    · obtain ⟨N,hN,hKN,hOne⟩ := hψ.2.2.2
      have hzn : z∈N := hKN (not_not.mp he)
      have hEq : d=ᶠ[𝓝 z] 0 := by
        filter_upwards [hN.mem_nhds hzn] with w hw
        simp [d,hOne hw]
      exact (continuousAt_const.congr hEq.symm).continuousWithinAt
  have hdl : LocallyIntegrableOn d (points U) volume := hd.locallyIntegrableOn U.isOpen.measurableSet
  obtain ⟨S,hS,hSsup⟩ := sourceTerm_test p s hm hb hK hKU hψ
  let N := MP-regular U d-ambientCovDist hUne hU hAU S
  have hN : Represents N (points A) (e.mean p s) := by
    intro φ hφ
    let φA : Test A := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    have hM := hMP.2 ψ hψ φ hφ
    have hi1 : Integrable (fun z=>e.mean p s z*φ z) := by
      change Integrable (fun z=>e.mean p s z*φA z)
      exact integrable_mul_test ((continuousOn_of_harmonic hb.1).mono (sdiff_subset_compl _ _)) φA
    have hi2 : Integrable (fun z=>d z*φ z) := integrable_mul_test hd φ
    have hMean : against (m+ψ*(e.mean p s-m)) φ=(∫ z,e.mean p s z*φ z)+∫ z,d z*φ z := by
      rw [←integral_add hi1 hi2]
      unfold against
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by dsimp [d];ring
    change MP φ-regular U d φ-ambientCovDist hUne hU hAU S φ=_
    rw [hM,regular_apply hdl,ambientCovDist_apply (U:=U) (A:=A) hUne hU hAU S φ,hS,hMean]
    have hcov : greenCov (points U\e.trace s) (e.sourceTerm p s m ψ) φ =
        zeroGFFTestCov (A:Set ℂ) (e.sourceTerm p s m ψ) φ := rfl
    rw [hcov]
    ring
  obtain ⟨MW,hMW,hEq⟩ := exists_plane_mean_patch hK hKU hb.1 hψ hN
  refine ⟨MW,hMW,S,hS,hSsup,?_⟩
  rw [hEq]
  change MP=MP-regular U d-ambientCovDist hUne hU hAU S+regular U d+ambientCovDist hUne hU hAU S
  abel

end IGBlueprint.Lib.N22_1
