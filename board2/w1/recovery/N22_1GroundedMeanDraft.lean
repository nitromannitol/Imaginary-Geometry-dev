import IGBlueprint.Lib.N22_1GroundCutoff
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N30_2EnergyDistribution

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- The forward grounded mean exists as an entire ambient distribution,
using the actual whole-plane conditional mean, a smooth correction
off the trace, and the zero-extended Green source. The trace part of
the original mean is retained by this construction. -/
theorem exists_groundedMean {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) {m ψ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1)
    {MW : PlaneField} (hMW : Represents MW (e.outside s) (e.mean p s)) :
    ∃ MP : Fld U,e.grounded p m s MP ∧
      ∃ S : Test U,(S:ℂ→ℝ)=e.sourceTerm p s m ψ ∧ tsupport S⊆points U\e.trace s ∧
      MP=restrictField U MW+
        regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU (A:=⟨points U\e.trace s,U.isOpen.sdiff hK⟩) sdiff_subset S := by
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
  let MP := restrictField U MW+regular U d+ambientCovDist hUne hU hAU S
  have hFixed (φ : Test U) (hφ : tsupport φ⊆points A) :
      MP φ=against (m+ψ*(e.mean p s-m)) φ+
        greenCov (points A) (e.sourceTerm p s m ψ) φ := by
    let φA : Test A := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    let φP := testIncl U (⊤:Window) φ
    have hφP : (φP:ℂ→ℝ)=φ := coe_testIncl le_top φ
    have hMW' : restrictField U MW φ=∫ z,e.mean p s z*φ z := by
      rw [restrictField_eq le_top,restrictDist_apply]
      change MW φP=_
      rw [hMW φP (by rw [hφP];exact hφ.trans (sdiff_subset_compl _ _)),hφP]
    have hi1 : Integrable (fun z=>e.mean p s z*φ z) := by
      change Integrable (fun z=>e.mean p s z*φA z)
      exact integrable_mul_test ((continuousOn_of_harmonic hb.1).mono (sdiff_subset_compl _ _)) φA
    have hi2 : Integrable (fun z=>d z*φ z) := integrable_mul_test hd φ
    change restrictField U MW φ+regular U d φ+ambientCovDist hUne hU hAU S φ=_
    rw [hMW',regular_apply hdl,ambientCovDist_apply (U:=U) (A:=A) hUne hU hAU S φ,hS,←integral_add hi1 hi2]
    unfold against
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by dsimp [d];ring
  refine ⟨MP,⟨hb,?_⟩,S,hS,hSsup,rfl⟩
  intro χ hχ φ hφ
  exact (hFixed φ hφ).trans (grounded_cutoff_identity p s hU hm hb hK hKU hψ hχ φ hφ)

end IGBlueprint.Lib.N22_1
