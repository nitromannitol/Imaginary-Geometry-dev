import IGBlueprint.Lib.N24_3UniformCollar
import QuantumZipper.Proofs.Complex.BasicsMontel
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3

/-- A locally bounded normal family on a connected doubled collar
is determined by pointwise convergence on any interior open patch.
The conclusion includes convergence of spatial derivatives. -/
theorem collar_normal_family {U I : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hI : IsOpen I) (hIn : I.Nonempty) (hIU : I⊆U)
    {F : ℕ→ℂ→ℂ} {f : ℂ→ℂ} (hFd : ∀ n,DifferentiableOn ℂ (F n) U)
    (hfd : DifferentiableOn ℂ f U)
    (hb : ∀ K⊆U,IsCompact K→∃ M,∀ n,∀ z∈K,‖F n z‖≤M)
    (hlim : ∀ z∈I,Tendsto (fun n=>F n z) atTop (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f atTop U ∧
      TendstoLocallyUniformlyOn (fun n=>deriv (F n)) (deriv f) atTop U := by
  have hconv : TendstoLocallyUniformlyOn F f atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    by_contra hnot
    rw [Metric.tendstoUniformlyOn_iff] at hnot
    push Not at hnot
    obtain ⟨ε,hε,hfreq⟩ := hnot
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ,g,hψ,hgd,hg⟩ := QuantumZipper.CA.montel hU
      (fun n=>hFd (φ n)) (fun L hLU hLc=>by
        obtain ⟨M,hM⟩ := hb L hLU hLc
        exact ⟨M,fun n=>hM (φ n)⟩)
    have he : EqOn g f I := by
      intro z hz
      exact tendsto_nhds_unique (hg.tendsto_at (hIU hz))
        ((hlim z hz).comp (hφ.comp hψ).tendsto_atTop)
    obtain ⟨z,hz⟩ := hIn
    have hEq := (hgd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hfd.analyticOnNhd hU) hUc (hIU hz)
      (Filter.eventually_of_mem (hI.mem_nhds hz) fun _ hw=>he hw)
    have hK' := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hg K hKU hK
    rw [Metric.tendstoUniformlyOn_iff] at hK'
    obtain ⟨k,hk⟩ := (hK' ε hε).exists
    obtain ⟨w,hw,hbw⟩ := hbad (ψ k)
    have hh := hk w hw
    rw [hEq (hKU hw)] at hh
    exact (not_lt.2 hbw) hh
  exact ⟨hconv,hconv.deriv (Eventually.of_forall hFd) hU⟩

end IGBlueprint.Lib.N24_3
