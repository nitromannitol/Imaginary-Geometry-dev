import IGBlueprint.Lib.N4_1ActualTargetRate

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
