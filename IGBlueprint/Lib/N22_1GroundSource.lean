import IGBlueprint.Lib.N22_1GroundClip
import Mathlib.Analysis.Complex.Harmonic.Analytic

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
open IGBlueprint
namespace IGBlueprint.Lib.N22_1

theorem d2_eq_at {f : ℂ→ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    d2 f v z=iteratedFDeriv ℝ 2 f z ![v,v] := by
  rw [iteratedFDeriv_two_apply]
  unfold d2
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem negLap_eq_at {f : ℂ→ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    negLap f z=-(2*π)⁻¹*Laplacian.laplacian f z := by
  rw [negLap,InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,d2_eq_at hf,d2_eq_at hf]
  ring

theorem negLap_smooth_at {f : ℂ→ℝ} {z : ℂ} (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (negLap f) z := by
  have hD (v : ℂ) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d2 f v) z := by
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y=>fderiv ℝ f y v) z :=
      (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
    exact (h1.fderiv_right (by simp)).clm_apply contDiffAt_const
  unfold negLap
  exact ((hD 1).add (hD Complex.I)).neg.div_const _

/-- The source in the frozen grounded identity is a genuine smooth
compact test supported away from the traced set. Harmonicity removes
the apparently singular part near the plateau. -/
theorem sourceTerm_test {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U) (hψ : plateau (e.trace s) U ψ 1) :
    ∃ φ : Test U,(φ : ℂ→ℝ)=e.sourceTerm p s m ψ ∧ tsupport φ⊆points U\e.trace s := by
  obtain ⟨hψs,hψc,hψU,N,hN,hKN,hone⟩ := hψ
  let f := ψ*(e.mean p s-m)
  let S := e.sourceTerm p s m ψ
  have hf (z : ℂ) (hz : z∈points U) (he : z∈e.outside s) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z :=
    hψs.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hb.1 z he)).contDiffAt.sub (_root_.HarmonicAt.analyticAt (hm z hz)).contDiffAt)
  have hSoutside (z : ℂ) (hz : z∈e.outside s) : S =ᶠ[𝓝 z] fun w=>-negLap f w := by
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  have hSnear (z : ℂ) (hz : z∈N∩points U) : S z=0 := by
    by_cases he : z∈e.outside s
    · have hEq : f=ᶠ[𝓝 z] fun w=>e.mean p s w-m w := by
        filter_upwards [hN.mem_nhds hz.1] with w hw
        simp only [f,Pi.mul_apply,Pi.sub_apply,hone hw,one_mul]
      have hh : InnerProductSpace.HarmonicAt f z := (InnerProductSpace.harmonicAt_congr_nhds hEq).2 ((hb.1 z he).sub (hm z hz.2))
      change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
    · exact indicator_of_notMem he _
  have hSfar (z : ℂ) (hz : z∉tsupport ψ) : S z=0 := by
    have hEq : f=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      simp only [f,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    have hh : InnerProductSpace.HarmonicAt f z := (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 0)
    have hl : negLap f z=0 := by rw [negLap_eq_at hh.1,hh.2.eq_of_nhds];simp
    by_cases he : z∈e.outside s
    · change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,hl,neg_zero]
    · exact indicator_of_notMem he _
  have hSsup : tsupport S⊆tsupport ψ := closure_minimal (fun z hz=>by by_contra hn;exact hz (hSfar z hn)) (isClosed_tsupport ψ)
  have hSnot : Disjoint (tsupport S) (N∩points U) := by
    apply Set.disjoint_left.2
    intro z hz hzn
    have he : z∈closure (Function.support S) := hz
    have hn : (N∩points U)∈𝓝 z := (hN.inter U.isOpen).mem_nhds hzn
    obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.1 he _ hn
    exact hws (hSnear w hw)
  have hScomp : tsupport S⊆points U\e.trace s := by
    intro z hz
    exact ⟨hψU (hSsup hz),fun h=>Set.disjoint_left.1 hSnot hz ⟨hKN h,hKU h⟩⟩
  have hSm : smooth S := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hfar : z∈tsupport ψ
    · have hu := hψU hfar
      by_cases he : z∈e.outside s
      · exact (negLap_smooth_at (hf z hu he)).neg.congr_of_eventuallyEq (hSoutside z he)
      · have hn : z∈N∩points U := ⟨hKN (by exact not_not.mp he),hu⟩
        have hEq : S=ᶠ[𝓝 z] fun _=>0 := (show ∀ᶠ w in 𝓝 z,w∈N∩points U from (hN.inter U.isOpen).mem_nhds hn).mono fun w hw=>hSnear w hw
        exact contDiffAt_const.congr_of_eventuallyEq hEq
    · have hEq : S=ᶠ[𝓝 z] fun _=>0 := (show ∀ᶠ w in 𝓝 z,w∉tsupport ψ from (isClosed_tsupport ψ).isOpen_compl.mem_nhds hfar).mono fun w hw=>hSfar w hw
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  let φ : Test U := ⟨S,hSm,hψc.of_isClosed_subset (isClosed_tsupport S) hSsup,hScomp.trans sdiff_subset⟩
  exact ⟨φ,rfl,hScomp⟩

end IGBlueprint.Lib.N22_1
