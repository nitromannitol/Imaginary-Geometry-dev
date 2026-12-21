import IGBlueprint.Lib.N28_2DenseVisits
import IGBlueprint.Lib.N23_1Approximation
import IGBlueprint.Lib.N29_1Z

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- On an actual ordinary capacity prefix, local lift simplicity
and strict growth yield dense open single visits on each compact
subinterval. The possible time before the lower cutoff is handled
separately using convergence to the seed. -/
theorem dense_single_visits_of_ordinary {e : PlaneRay} {L T : ℝ}
    (hg : e.geometricTo T) (ho : e.ordinaryTo T) :
    IsOpen {s | ¬ (s ∈ Icc L T ∧ ∃ t ∈ Icc L T, s ≠ t ∧ e.η s = e.η t)} ∧
    Dense {s | ¬ (s ∈ Icc L T ∧ ∃ t ∈ Icc L T, s ≠ t ∧ e.η s = e.η t)} := by
  let f := e.η ∘ min T
  have hf : Continuous f := hg.2.2.1.comp_continuous (continuous_const.min continuous_id)
    (fun t => min_le_left _ _)
  have hval (t : ℝ) (ht : t ≤ T) : f t = e.η t := by
    simp [f,min_eq_right ht]
  obtain ⟨l,hlc,hli,hle⟩ := ho.2.1
  have hlocal (s : ℝ) (hs : s ∈ Icc L T) : ∃ N ∈ 𝓝 s, InjOn f (N ∩ Icc L T) := by
    have hball : ∀ᶠ t in 𝓝[Iic T] s, l t ∈ Metric.ball (l s) 1 :=
      (hlc s hs.2).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    obtain ⟨N,hN,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hball
    refine ⟨N,hN,?_⟩
    intro x hx y hy he
    apply hli hx.2.2 hy.2.2
    apply N29_1.exp_injOn_ball (l s) (hsub ⟨hx.1,hx.2.2⟩) (hsub ⟨hy.1,hy.2.2⟩)
    rw [hle x hx.2.2,hle y hy.2.2,← hval x hx.2.2,← hval y hy.2.2]
    exact he
  have hnew (r t s : ℝ) (hrt : r < t) (hsr : s < r) (htT : t ≤ T) :
      ¬ f '' Icc r t ⊆ f '' Iic s := by
    intro h
    apply (ho.1 r t hrt htT).1
    rw [N23_1.portion_finiteTrace_of_geometricTo hg hrt.le htT]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩ := h (mem_image_of_mem f hx)
    have hyT : y ≤ T := hy.trans (hsr.le.trans (hrt.le.trans htT))
    rw [hval y hyT,hval x (hx.2.trans htT)] at hyx
    exact Or.inr ⟨y,hy.trans hsr.le,hyx⟩
  have h := dense_single_visits hf hlocal hnew
  have he : {s | ¬ (s ∈ Icc L T ∧ ∃ t ∈ Icc L T, s ≠ t ∧ f s = f t)} =
      {s | ¬ (s ∈ Icc L T ∧ ∃ t ∈ Icc L T, s ≠ t ∧ e.η s = e.η t)} := by
    ext s
    simp only [mem_setOf_eq]
    congr 1
    constructor <;> rintro ⟨hs,t,ht,hne,he⟩
    · exact ⟨hs,t,ht,hne,by simpa only [hval s hs.2,hval t ht.2] using he⟩
    · exact ⟨hs,t,ht,hne,by rw [hval s hs.2,hval t ht.2]; exact he⟩
  rwa [he] at h

end IGBlueprint.Lib.N28_2
