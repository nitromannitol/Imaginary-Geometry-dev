import IGBlueprint.Lib.N25_6ProjectionCollars
import IGBlueprint.Lib.N25_6TubeDirichlet

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE QuantumZipper

/-- The actual compact cutoff of the harmonic cap target difference
is smooth on the whole half-plane, including the zero extension. -/
theorem cutoff_target_smooth {C : Cap} (hC : C.valid) {a : ℂ} (ha : 0<a.im)
    (haC : a∉closure (points C.inside)) {χ : ℂ→ℝ}
    {P : ℂ→ℂ} (hPc : ContinuousOn P (closure (points C.inside)))
    (hPd : DifferentiableOn ℂ P (points C.inside))
    (hPe : ∀ z∈closure (points C.inside),Complex.exp (P z)=I*(z-a))
    (hPr : ∀ x∈C.flat,P x=Complex.log (I*((x:ℂ)-a)))
    (hχ : smooth χ) (hSupp : tsupport χ∩H⊆points C.inside)
    (u b : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z=>χ z*tubeTargetDiff u b a P z) H := by
  obtain ⟨-,hharm,-⟩ := tubeTargetDiff_harmonic hC ha haC hPc hPd hPe hPr u b
  intro z hz
  by_cases hs : z∈tsupport χ
  · have hV := hSupp ⟨hs,hz⟩
    exact (hχ.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hharm z hV)).contDiffAt)).contDiffWithinAt
  · have he : χ=ᶠ[𝓝 z] (fun _=>0) := notMem_tsupport_iff_eventuallyEq.1 hs
    have hzero : (fun z=>χ z*tubeTargetDiff u b a P z)=ᶠ[𝓝 z] (fun _=>0) :=
      he.mono fun w hw=>by simp [hw]
    exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt

/-- At every real point the compact shifted cap field locally agrees
on the upper side with the cutoff times the principal target difference.
This holds also at the endpoints and outside the real base. -/
theorem cutoff_target_principal_near_real {C : Cap} (hC : C.valid) {a : ℂ} (ha : 0<a.im)
    {P : ℂ→ℂ} (hPc : ContinuousOn P (closure (points C.inside)))
    (hPe : ∀ z∈closure (points C.inside),Complex.exp (P z)=I*(z-a))
    (hPr : ∀ x∈C.flat,P x=Complex.log (I*((x:ℂ)-a)))
    {χ : ℂ→ℝ} (hSupp : tsupport χ∩H⊆points C.inside)
    (u b : ℝ) (x : ℝ) :
    ∀ᶠ z in 𝓝[H] (x:ℂ),χ z*tubeTargetDiff u b a P z=χ z*targetDiff u b a z := by
  by_cases hx : (x:ℂ)∈closure (points C.inside)
  · have hflat := N4_1.cap_real_mem_flat_of_closure hC hx
    have hpos : 0<(I*((x:ℂ)-a)).re := re_I_mul_sub_pos (by simpa using ha)
    have hEq := eventually_nhdsWithin_iff.1 (log_eq_near_anchor hPc
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn) hPe hx hpos (hPr x hflat))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hEq,self_mem_nhdsWithin] with z hz hzH
    by_cases hχz : χ z=0
    · simp [hχz]
    · have hzC := hSupp ⟨subset_tsupport _ hχz,hzH⟩
      rw [tubeTargetDiff,hz (subset_closure hzC),lowerTargetLog,targetDiff,Complex.log_im,Complex.log_im]
      simp only [Pi.mul_apply,Pi.sub_apply,id_eq]
  · have hOut : ∀ᶠ z in 𝓝 (x:ℂ),z∉closure (points C.inside) :=
      isClosed_closure.isOpen_compl.mem_nhds hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds hOut,self_mem_nhdsWithin] with z hz hzH
    have hχz : χ z=0 := by
      by_contra hne
      exact hz (subset_closure (hSupp ⟨subset_tsupport _ hne,hzH⟩))
    simp [hχz]

end IGBlueprint.Lib.N25_6
