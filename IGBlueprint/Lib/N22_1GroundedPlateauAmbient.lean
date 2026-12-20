import IGBlueprint.Lib.N22_1GroundCutoff
import IGBlueprint.Lib.N22_1GroundedCorrection

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF

/-- The change of plateau cancels on all ambient tests, including tests
which cross the trace. This lets the same full distributional mean be
used with whichever plateau is convenient for each side of the seam. -/
theorem grounded_plateau_ambient_identity {e : PlaneRay} {U : Window}
    (p : Seed) (s : ℝ) (hU : ZBAdmissible U) {m ψ χ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) (hχ : plateau (e.trace s) U χ 1)
    (S T : Test U) (hS : (S:ℂ→ℝ)=e.sourceTerm p s m ψ)
    (hT : (T:ℂ→ℝ)=e.sourceTerm p s m χ)
    (hSsup : tsupport S⊆points U\e.trace s) (hTsup : tsupport T⊆points U\e.trace s)
    (φ : Test U) :
    against (fun z=>(1-ψ z)*(m z-e.mean p s z)) φ+greenCov (points U\e.trace s) S φ=
      against (fun z=>(1-χ z)*(m z-e.mean p s z)) φ+greenCov (points U\e.trace s) T φ := by
  let A : Window := ⟨points U\e.trace s,U.isOpen.sdiff hK⟩
  have hAU : A≤U := sdiff_subset
  let f : zsSub A := ⟨fun z=>(ψ z-χ z)*(e.mean p s z-m z),plateau_difference_test p s hm hb hK hKU hψ hχ⟩
  have hDiff : ((S-T : Test U):ℂ→ℝ)=negLap (-f.1) := by
    funext z
    change S z-T z=negLap (-f.1) z
    rw [show S z=e.sourceTerm p s m ψ z from congrFun hS z,show T z=e.sourceTerm p s m χ z from congrFun hT z]
    by_cases hz : z∈points A
    · have hψa : ContDiffAt ℝ 2 (ψ*(e.mean p s-m)) z := (hψ.1.contDiffAt.mul
        ((_root_.HarmonicAt.analyticAt (hb.1 z hz.2)).contDiffAt.sub
          (_root_.HarmonicAt.analyticAt (hm z hz.1)).contDiffAt)).of_le (by simp)
      have hχa : ContDiffAt ℝ 2 (χ*(e.mean p s-m)) z := (hχ.1.contDiffAt.mul
        ((_root_.HarmonicAt.analyticAt (hb.1 z hz.2)).contDiffAt.sub
          (_root_.HarmonicAt.analyticAt (hm z hz.1)).contDiffAt)).of_le (by simp)
      have he : -f.1=χ*(e.mean p s-m)-ψ*(e.mean p s-m) := by funext w;change -((ψ w-χ w)*(e.mean p s w-m w))=_;simp only [Pi.sub_apply,Pi.mul_apply];ring
      have hout : z∈e.outside s := hz.2
      simp only [PlaneRay.sourceTerm,indicator_of_mem hout]
      rw [he]
      change -negLap (ψ*(e.mean p s-m)) z - -negLap (χ*(e.mean p s-m)) z = negLap (fun x=>(χ*(e.mean p s-m)) x-(ψ*(e.mean p s-m)) x) z
      rw [negLap_eq_at (hχa.sub hψa),negLap_eq_at hψa,negLap_eq_at hχa]
      change _ = -(2*π)⁻¹*Laplacian.laplacian (χ*(e.mean p s-m)-ψ*(e.mean p s-m)) z
      rw [hχa.laplacian_sub hψa]
      ring
    · have hzero : z∉tsupport (-f.1) := fun h=>hz (f.2.2.2 ((tsupport_neg f.1) ▸ h))
      have hf0 : (-f.1)=ᶠ[𝓝 z] fun _=>0 := by
        filter_upwards [(isClosed_tsupport (-f.1)).isOpen_compl.mem_nhds hzero] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hh : InnerProductSpace.HarmonicAt (-f.1) z := (InnerProductSpace.harmonicAt_congr_nhds hf0).2 (InnerProductSpace.harmonicAt_const 0)
      rw [←congrFun hS z,←congrFun hT z,image_eq_zero_of_notMem_tsupport (fun h=>hz (hSsup h)),
        image_eq_zero_of_notMem_tsupport (fun h=>hz (hTsup h)),sub_zero,negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
  have hGreen : greenCov (points A) (S:ℂ→ℝ) φ-greenCov (points A) (T:ℂ→ℝ) φ=-(∫ z,f.1 z*φ z) := by
    rw [←ambientCov_sub hU hAU S T φ]
    change greenCov (points A) ((S-T : Test U):ℂ→ℝ) φ=_
    rw [hDiff,show -f.1=(-f:zsSub A).1 from rfl,ambient_green_laplacian hU hAU (-f) φ]
    simp only [Submodule.coe_neg,Pi.neg_apply,neg_mul,integral_neg]
  let d (g : ℂ→ℝ) (z : ℂ) := (1-g z)*(m z-e.mean p s z)
  have hcont (g : ℂ→ℝ) (hg : plateau (e.trace s) U g 1) : ContinuousOn (d g) (points U) := by
    intro z hz
    exact ((grounded_correction_smooth p s hm hb hg z hz).continuousAt).continuousWithinAt
  have hψi := integrable_mul_test (hcont ψ hψ) φ
  have hχi := integrable_mul_test (hcont χ hχ) φ
  have hf : (∫ z,d ψ z*φ z)-(∫ z,d χ z*φ z)=∫ z,f.1 z*φ z := by
    rw [←integral_sub hψi hχi]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change d ψ z*φ z-d χ z*φ z=f.1 z*φ z
      dsimp [d,f]
      ring
  change (∫ z,d ψ z*φ z)+greenCov (points A) S φ=(∫ z,d χ z*φ z)+greenCov (points A) T φ
  linarith
end IGBlueprint.Lib.N22_1
