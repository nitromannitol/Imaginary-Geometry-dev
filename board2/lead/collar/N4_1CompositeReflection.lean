import IGBlueprint.Lib.N4_1PassiveChart
import IGBlueprint.Lib.N4_1JointHolomorphic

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
