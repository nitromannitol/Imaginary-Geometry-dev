import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N22_1AmbientLaplacian

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The difference of any two cutoffs of the prescribed mean is a
smooth compactly supported function in the surviving open complement. -/
theorem plateau_difference_test {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    {m ψ χ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) (hχ : plateau (e.trace s) U χ 1) :
    (fun z=>(ψ z-χ z)*(e.mean p s z-m z))∈zeroSpace (points U\e.trace s) := by
  obtain ⟨hψs,hψc,hψU,N,hN,hKN,hψone⟩ := hψ
  obtain ⟨hχs,hχc,hχU,M,hM,hKM,hχone⟩ := hχ
  let d := fun z=>ψ z-χ z
  have hds : tsupport d⊆tsupport ψ∪tsupport χ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).union (isClosed_tsupport χ))
    intro z hz
    by_contra h
    have hψz : z∉tsupport ψ := fun h'=>h (Or.inl h')
    have hχz : z∉tsupport χ := fun h'=>h (Or.inr h')
    exact hz (by simp [d,image_eq_zero_of_notMem_tsupport hψz,image_eq_zero_of_notMem_tsupport hχz])
  have hK' : Disjoint (tsupport d) (N∩M) := by
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.1 hz _ ((hN.inter hM).mem_nhds hz')
    exact hws (by simp [d,hψone hw.1,hχone hw.2])
  have hdA : tsupport d⊆points U\e.trace s := by
    intro z hz
    refine ⟨(union_subset hψU hχU) (hds hz),?_⟩
    exact fun h=>Set.disjoint_left.1 hK' hz ⟨hKN h,hKM h⟩
  let f := fun z=>d z*(e.mean p s z-m z)
  have hfS : tsupport f⊆tsupport d := tsupport_mul_subset_left
  have hfC : HasCompactSupport f := (hψc.union hχc).of_isClosed_subset (isClosed_tsupport f) (hfS.trans hds)
  refine ⟨?_,hfC,hfS.trans hdA⟩
  apply contDiff_iff_contDiffAt.2
  intro z
  by_cases hz : z∈tsupport d
  · have hzA := hdA hz
    exact (hψs.contDiffAt.sub hχs.contDiffAt).mul
      ((_root_.HarmonicAt.analyticAt (hb.1 z hzA.2)).contDiffAt.sub
        (_root_.HarmonicAt.analyticAt (hm z hzA.1)).contDiffAt)
  · have he : f=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(isClosed_tsupport d).isOpen_compl.mem_nhds hz] with w hw
      simp only [f,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The frozen grounded formula is independent of the smooth plateau.
The change in the Laplacian source cancels the compact smooth change
of the prescribed mean. -/
theorem grounded_cutoff_identity {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) {m ψ χ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) (hχ : plateau (e.trace s) U χ 1)
    (φ : Test U) (hφ : tsupport φ⊆points U\e.trace s) :
    against (m+ψ*(e.mean p s-m)) φ+greenCov (points U\e.trace s) (e.sourceTerm p s m ψ) φ=
      against (m+χ*(e.mean p s-m)) φ+greenCov (points U\e.trace s) (e.sourceTerm p s m χ) φ := by
  let A : Window := ⟨points U\e.trace s,U.isOpen.sdiff hK⟩
  have hAU : A≤U := sdiff_subset
  let f : zsSub A := ⟨fun z=>(ψ z-χ z)*(e.mean p s z-m z),plateau_difference_test p s hm hb hK hKU hψ hχ⟩
  obtain ⟨S,hS,hSsup⟩ := sourceTerm_test p s hm hb hK hKU hψ
  obtain ⟨T,hT,hTsup⟩ := sourceTerm_test p s hm hb hK hKU hχ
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
  rw [←hS,←hT] at *
  have hInt (b : ℂ→ℝ) (hb' : smooth b) : Integrable (fun z=>(m z+b z*(e.mean p s z-m z))*φ z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · apply continuous_iff_continuousAt.2
      intro z
      by_cases hz : z∈points A
      · exact ((hm z hz.1).1.continuousAt.add (hb'.continuous.continuousAt.mul ((hb.1 z hz.2).1.continuousAt.sub (hm z hz.1).1.continuousAt))).mul φ.continuous.continuousAt
      · have hn : ∀ᶠ w in 𝓝 z,w∉tsupport φ := (isClosed_tsupport (φ:ℂ→ℝ)).isOpen_compl.mem_nhds (fun h=>hz (hφ h))
        exact (continuousAt_const (y:=(0:ℝ))).congr (hn.mono fun w hw=>by simp [image_eq_zero_of_notMem_tsupport hw])
    · exact φ.hasCompactSupport.mul_left
  have hMean : against (m+ψ*(e.mean p s-m)) φ-against (m+χ*(e.mean p s-m)) φ=∫ z,f.1 z*φ z := by
    unfold against
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    rw [←integral_sub (hInt ψ hψ.1) (hInt χ hχ.1)]
    congr 1
    funext z
    change _=(ψ z-χ z)*(e.mean p s z-m z)*φ z
    ring
  change _+greenCov (points A) (S:ℂ→ℝ) φ=_+greenCov (points A) (T:ℂ→ℝ) φ
  linarith

end IGBlueprint.Lib.N22_1
