import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! On a compact time interval, joint continuity of holomorphic
maps on a fixed open reflected region implies joint continuity of
each spatial derivative there. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_deriv_family {J : Set ℝ} (hJ : IsCompact J) {O : Set ℂ} (hO : IsOpen O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hloc : TendstoLocallyUniformlyOn f (f t) (𝓝[J] t) O := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).2 ?_
    intro K hKO hK
    exact ((hJ.prod hK).uniformContinuousOn_of_continuous (hc.mono (prod_mono subset_rfl hKO))).tendstoUniformlyOn ht
  have he : ∀ᶠ s in 𝓝[J] t, s ∈ J := self_mem_nhdsWithin
  have hd' : TendstoLocallyUniformlyOn (fun t => deriv (f t)) (deriv (f t)) (𝓝[J] t) O :=
    hloc.deriv (he.mono fun s hs => hf s hs) hO
  have hu := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hd') z hz
  rw [ContinuousWithinAt,nhdsWithin_prod_eq]
  have htend : Tendsto (fun p : ℝ × ℂ => deriv (f t) p.2) (𝓝[J] t ×ˢ 𝓝[O] z) (𝓝 (deriv (f t) z)) :=
    ((hf t ht).deriv hO).continuousOn z hz |>.tendsto.comp tendsto_snd
  exact htend.congr_uniformity hu

theorem continuousOn_second_deriv_family {J : Set ℝ} (hJ : IsCompact J) {O : Set ℂ} (hO : IsOpen O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (J ×ˢ O) :=
  continuousOn_deriv_family hJ hO (fun t ht => (hf t ht).deriv hO)
    (continuousOn_deriv_family hJ hO hf hc)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_deriv_family
#print axioms IGBlueprint.Lib.N4_1.continuousOn_second_deriv_family
