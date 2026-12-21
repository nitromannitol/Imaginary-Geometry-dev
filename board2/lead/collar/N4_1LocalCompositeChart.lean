import IGBlueprint.Lib.N4_1PassiveLocalTube
import IGBlueprint.Lib.N4_1CompositeReflection

/-! The protected retargeted reflected rectangle and the passive
Möbius map give a full original-coordinate convex reflected chart
near each capacity time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem local_composite_chart {a T U : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ} (hsep : IsSep w vk T)
    {t L R : ℝ} (ht : t ∈ Icc 0 T) (hR : R < vk t.toNNReal)
    {O' : Set ℂ} (hO' : IsOpen O') (hmap : MapsTo (mobC a w vk t) (Complex.ofReal '' Icc L R) O')
    {C : ℝ → ℝ} (hC : ContinuousOn C (Icc 0 T)) (hCU : MapsTo C (Icc 0 T) (Icc 0 U))
    {ν : ℝ} (hν : 0 < ν) {G : ℝ → ℂ → ℂ}
    (hG : ∀ s ∈ Icc 0 U ∩ closedBall (C t) ν, DifferentiableOn ℂ (G s) O' ∧ InjOn (G s) O')
    (hGc : ContinuousOn (fun p : ℝ × ℂ => G p.1 p.2) ((Icc 0 U ∩ closedBall (C t) ν) ×ˢ O')) :
    ∃ ε > 0, ∃ η > 0,
      let J := Icc (0 : ℝ) T ∩ closedBall t ε
      let O := thickening η (Complex.ofReal '' Icc L R)
      let F := fun s => G (C s) ∘ mobC a w vk s
      IsOpen O ∧ Convex ℝ O ∧ (Complex.ofReal '' Icc L R) ⊆ O ∧
      (∀ s ∈ J, DifferentiableOn ℂ (F s) O ∧ InjOn (F s) O) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) ∧
      MapsTo C J (Icc 0 U ∩ closedBall (C t) ν) ∧
      (∀ u ∈ J, MapsTo (mobC a w vk u) O O') := by
  obtain ⟨ε₁,hε₁,η,hη,hO,hconv,hK,hpole,hM⟩ := passive_local_tube hsep ht hR hO' hmap
  obtain ⟨ε₂,hε₂,hnear⟩ := Metric.continuousWithinAt_iff.1 (hC t ht) ν hν
  let ε := min ε₁ (ε₂/2)
  have hε : 0 < ε := lt_min hε₁ (by positivity)
  let J := Icc (0 : ℝ) T ∩ closedBall t ε
  have hJ : J ⊆ Icc 0 T := inter_subset_left
  have hJc : IsCompact J := isCompact_Icc.inter_right isClosed_closedBall
  have hJ₁ : J ⊆ Icc 0 T ∩ closedBall t ε₁ := inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_left _ _))
  have hCJ : MapsTo C J (Icc 0 U ∩ closedBall (C t) ν) := by
    rintro s ⟨hs,hsb⟩
    refine ⟨hCU hs,?_⟩
    exact (hnear hs (hsb.trans_lt ((min_le_right ε₁ (ε₂/2)).trans_lt (half_lt_self hε₂)))).le
  obtain ⟨hF,hFc,hFd,hFdd⟩ := composite_reflection_on_region ha hsep hJ hJc hO
    (fun s hs z hz => hpole s (hJ₁ hs) z hz) (hC.mono hJ) hCJ (fun s hs => hM s (hJ₁ hs)) hG hGc
  exact ⟨ε,hε,η,hη,hO,hconv,hK,hF,hFc,hFd,hFdd,hCJ,fun u hu => hM u (hJ₁ hu)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.local_composite_chart
