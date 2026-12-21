import IGBlueprint.Lib.N4_1ActualTargetRate
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.HeineCantor


/-! On a region clear of the passive pole the actual time-dependent
Möbius chart is holomorphic, injective, and jointly continuous. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem mobC_hasDerivAt {a : ℝ} {w vk : ℝ≥0 → ℝ} {t : ℝ} {z : ℂ}
    (hz : z ≠ (vk t.toNNReal : ℂ)) :
    HasDerivAt (mobC a w vk t) ((alpha a w vk t : ℂ) / ((vk t.toNNReal : ℂ)-z)^2) z := by
  have hn := sub_ne_zero.2 hz.symm
  have hd := (hasDerivAt_const z (vk t.toNNReal : ℂ)).sub (hasDerivAt_id' z)
  have he := (hasDerivAt_const z (beta a w vk t : ℂ)).add ((hasDerivAt_const z (alpha a w vk t : ℂ)).div hd hn)
  change HasDerivAt (mobC a w vk t) _ _ at he
  convert he using 1 <;> simp [Pi.sub_apply]

theorem mobC_injOn {a : ℝ} (ha : 0 < a) (w vk : ℝ≥0 → ℝ) (t : ℝ) :
    InjOn (mobC a w vk t) ({(vk t.toNNReal : ℂ)}ᶜ) := by
  intro z hz q hq he
  have hzn : (vk t.toNNReal : ℂ)-z ≠ 0 := sub_ne_zero.2 (fun h => hz h.symm)
  have hqn : (vk t.toNNReal : ℂ)-q ≠ 0 := sub_ne_zero.2 (fun h => hq h.symm)
  have hn : (alpha a w vk t : ℂ) ≠ 0 := ofReal_ne_zero.2 (alpha_pos ha _ _ _).ne'
  unfold mobC at he
  have h := add_left_cancel he
  rw [div_eq_div_iff hzn hqn] at h
  have he' := mul_left_cancel₀ hn h
  exact (sub_right_inj.mp he').symm

theorem continuousOn_mobC_family {a T : ℝ} {w vk : ℝ≥0 → ℝ} (hs : IsSep w vk T)
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) {O : Set ℂ}
    (hn : ∀ t ∈ J, ∀ z ∈ O, z ≠ (vk t.toNNReal : ℂ)) :
    ContinuousOn (fun p : ℝ × ℂ => mobC a w vk p.1 p.2) (J ×ˢ O) := by
  have ha : ContinuousOn (fun p : ℝ × ℂ => (alpha a w vk p.1 : ℂ)) (J ×ˢ O) :=
    continuous_ofReal.comp_continuousOn (hs.continuousOn_alpha.comp continuous_fst.continuousOn fun p hp => hJ hp.1)
  have hb : ContinuousOn (fun p : ℝ × ℂ => (beta a w vk p.1 : ℂ)) (J ×ˢ O) :=
    continuous_ofReal.comp_continuousOn (hs.continuousOn_beta.comp continuous_fst.continuousOn fun p hp => hJ hp.1)
  have hv : ContinuousOn (fun p : ℝ × ℂ => (vk p.1.toNNReal : ℂ)) (J ×ˢ O) :=
    continuous_ofReal.comp_continuousOn (hs.cont_vk.comp continuous_fst.continuousOn fun p hp => hJ hp.1)
  exact hb.add (ha.div (hv.sub continuous_snd.continuousOn) fun p hp => sub_ne_zero.2 (hn p.1 hp.1 p.2 hp.2).symm)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mobC_hasDerivAt
#print axioms IGBlueprint.Lib.N4_1.mobC_injOn
#print axioms IGBlueprint.Lib.N4_1.continuousOn_mobC_family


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


/-! The complete reflected coordinate is the composition of the
canonical moving map-out and the actual passive Möbius change. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem composite_reflection_on_region {a T : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ} (hs : IsSep w vk T)
    {J J' : Set ℝ} (hJ : J ⊆ Icc 0 T) (hJc : IsCompact J) {O O' : Set ℂ} (hO : IsOpen O)
    (hn : ∀ t ∈ J, ∀ z ∈ O, z ≠ (vk t.toNNReal : ℂ))
    {s : ℝ → ℝ} (hs' : ContinuousOn s J) (hsJ : MapsTo s J J')
    (hM : ∀ t ∈ J, MapsTo (mobC a w vk t) O O')
    {R : ℝ → ℂ → ℂ} (hR : ∀ t ∈ J', DifferentiableOn ℂ (R t) O' ∧ InjOn (R t) O')
    (hRc : ContinuousOn (fun p : ℝ × ℂ => R p.1 p.2) (J' ×ˢ O')) :
    let F := fun t => R (s t) ∘ mobC a w vk t
    (∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) := by
  intro F
  have hMc := continuousOn_mobC_family (a := a) hs hJ hn
  have hF : ∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O := by
    intro t ht
    have hm : DifferentiableOn ℂ (mobC a w vk t) O := fun z hz => (mobC_hasDerivAt (a := a) (w := w) (hn t ht z hz)).differentiableAt.differentiableWithinAt
    have hi := (mobC_injOn ha w vk t).mono (fun z hz => hn t ht z hz)
    exact ⟨(hR _ (hsJ ht)).1.comp hm (hM t ht),(hR _ (hsJ ht)).2.comp hi (hM t ht)⟩
  have hsc : ContinuousOn (fun p : ℝ × ℂ => s p.1) (J ×ˢ O) := hs'.comp continuous_fst.continuousOn fun p hp => hp.1
  have hc : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) :=
    hRc.comp (hsc.prodMk hMc) fun p hp => ⟨hsJ hp.1,hM p.1 hp.1 hp.2⟩
  exact ⟨hF,hc,continuousOn_deriv_family hJc hO (fun t ht => (hF t ht).1) hc,
    continuousOn_second_deriv_family hJc hO (fun t ht => (hF t ht).1) hc⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.composite_reflection_on_region
