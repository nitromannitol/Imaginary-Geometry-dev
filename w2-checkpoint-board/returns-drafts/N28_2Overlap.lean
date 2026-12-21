import IGBlueprint.Lib.N28_2SingleVisits

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A continuous injective compact arc has a continuous inverse on its image. -/
theorem continuous_time_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun S hS => ⟨f '' (K ∩ S),
    ((hK.inter_right hS).image_of_continuousOn (hf.mono inter_subset_left)).isClosed,?_⟩
  ext y
  simp only [mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    rw [hi.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x,⟨hx,hy⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨x,⟨hx,hxS⟩,rfl⟩,_⟩
    exact ⟨by rw [hi.leftInvOn_invFunOn hx]; exact hxS,x,hx,rfl⟩

/-- An overlap containing a nondegenerate directed simple arc forces a
nondegenerate interval on the other simple arc to have the same image.
This also covers opposite traversal directions. -/
theorem overlap_contains_interval {f : ℝ → ℂ} {a b c d : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hcd : ContinuousOn f (Icc c d)) (hj : InjOn f (Icc c d))
    (hsub : f '' Icc a b ⊆ f '' Icc c d) :
    ∃ r t, r < t ∧ Icc r t ⊆ Icc c d ∧ f '' Icc r t ⊆ f '' Icc a b := by
  let R := Function.invFunOn f (Icc c d) ∘ f
  have hR (x : ℝ) (hx : x ∈ Icc a b) : R x ∈ Icc c d ∧ f (R x) = f x := by
    obtain ⟨y,hy,hyx⟩ := hsub (mem_image_of_mem f hx)
    have he : R x = y := by
      change Function.invFunOn f (Icc c d) (f x) = y
      rw [← hyx]
      exact hj.leftInvOn_invFunOn hy
    rw [he]
    exact ⟨hy,hyx⟩
  have hRc : ContinuousOn R (Icc a b) :=
    (continuous_time_inverse isCompact_Icc hcd hj).comp hc hsub
  have hcon : IsPreconnected (R '' Icc a b) := isPreconnected_Icc.image R hRc
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hne : R a ≠ R b := by
    intro he
    apply hab.ne
    apply hi ha hb
    rw [← (hR a ha).2,← (hR b hb).2,he]
  let r := min (R a) (R b)
  let t := max (R a) (R b)
  have hrt : r < t := min_lt_max.2 hne
  have hr : r ∈ R '' Icc a b := by
    dsimp [r]; rcases le_total (R a) (R b) with h | h
    · rw [min_eq_left h]; exact mem_image_of_mem _ ha
    · rw [min_eq_right h]; exact mem_image_of_mem _ hb
  have ht : t ∈ R '' Icc a b := by
    dsimp [t]; rcases le_total (R a) (R b) with h | h
    · rw [max_eq_right h]; exact mem_image_of_mem _ hb
    · rw [max_eq_left h]; exact mem_image_of_mem _ ha
  have hI := hcon.ordConnected.out hr ht
  refine ⟨r,t,hrt,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hI hx
    exact (hR y hy).1
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hI hx
    exact ⟨y,hy,(hR y hy).2.symm⟩

end IGBlueprint.Lib.N28_2
