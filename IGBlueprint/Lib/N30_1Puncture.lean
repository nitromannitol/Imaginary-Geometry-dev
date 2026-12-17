import IGBlueprint.Lib.N30_1Arc
import Mathlib.Algebra.Field.Periodic

/-! Removing a boundary point leaves a finite preconnected cover when the boundary is
covered by finitely many injective arcs or periodically parametrized Jordan curves. -/

set_option autoImplicit false

open Set Topology

namespace IGBlueprint.Lib.N30_1Puncture

variable {Y : Type*} [TopologicalSpace Y]

/-- Splitting the parameter set at the preimage of a removed point gives a cover by at
most two preconnected sets. An endpoint contributes an empty piece. -/
theorem image_sdiff_singleton {S : Set ℝ} {f : ℝ → Y} (hS : Convex ℝ S)
    (hf : ContinuousOn f S) (hi : InjOn f S) (p : Y) :
    ∃ A B : Set Y, IsPreconnected A ∧ IsPreconnected B ∧ f '' S \ {p} = A ∪ B := by
  by_cases hp : p ∈ f '' S
  · obtain ⟨t, ht, rfl⟩ := hp
    refine ⟨f '' (S ∩ Iio t), f '' (S ∩ Ioi t), ?_, ?_, ?_⟩
    · exact (hS.inter (convex_Iio t)).isPreconnected.image f (hf.mono inter_subset_left)
    · exact (hS.inter (convex_Ioi t)).isPreconnected.image f (hf.mono inter_subset_left)
    · ext y
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hne⟩
        have hst : s ≠ t := fun e => hne (mem_singleton_iff.mpr (congrArg f e))
        rcases lt_or_gt_of_ne hst with h | h
        · exact Or.inl ⟨s, ⟨hs, h⟩, rfl⟩
        · exact Or.inr ⟨s, ⟨hs, h⟩, rfl⟩
      · rintro (⟨s, ⟨hs, hst⟩, rfl⟩ | ⟨s, ⟨hs, hts⟩, rfl⟩)
        · exact ⟨mem_image_of_mem f hs, fun h => hst.ne (hi hs ht (mem_singleton_iff.mp h))⟩
        · exact ⟨mem_image_of_mem f hs, fun h => hts.ne' (hi hs ht (mem_singleton_iff.mp h))⟩
  · refine ⟨f '' S, ∅, hS.isPreconnected.image f hf, isPreconnected_empty, ?_⟩
    rw [union_empty]
    exact sdiff_eq_left.mpr (disjoint_singleton_right.mpr hp)

omit [TopologicalSpace Y] in
/-- A periodic parametrization takes every value in a half-open period. -/
theorem image_Ico_eq_range {f : ℝ → Y} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic f T) :
    f '' Ico 0 T = range f := by
  have hu : f '' Icc 0 T = range f := by
    simpa only [zero_add, uIcc_of_le hT.le] using hp.image_uIcc hT.ne' 0
  refine (image_subset_range _ _).antisymm ?_
  rw [← hu]
  rintro y ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with h | rfl
  · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
  · exact ⟨0, ⟨le_rfl, hT⟩, by simpa using (hp 0).symm⟩

/-- A Jordan boundary curve in periodic coordinates has the same two-piece cover. -/
theorem periodic_range_sdiff_singleton {f : ℝ → Y} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hp : Function.Periodic f T) (hi : InjOn f (Ico 0 T)) (p : Y) :
    ∃ A B : Set Y, IsPreconnected A ∧ IsPreconnected B ∧ range f \ {p} = A ∪ B := by
  rw [← image_Ico_eq_range hT hp]
  exact image_sdiff_singleton (convex_Ico _ _) hf.continuousOn hi p

/-- The whole punctured boundary is covered by two sets for each curve in its original
finite cover. Each member lies in the punctured boundary. -/
theorem finite_union_sdiff_singleton {ι : Type*} [Finite ι] {K : ι → Set Y} {p : Y}
    (hK : ∀ i, ∃ A B : Set Y, IsPreconnected A ∧ IsPreconnected B ∧ K i \ {p} = A ∪ B) :
    ∃ L : ι × Bool → Set Y, (∀ i, IsPreconnected (L i)) ∧
      (⋃ i, K i) \ {p} = ⋃ j, L j := by
  choose A B hA hB hEq using hK
  refine ⟨fun j => if j.2 then A j.1 else B j.1, ?_, ?_⟩
  · rintro ⟨i, e⟩
    cases e <;> simp [hA, hB]
  · ext y
    constructor
    · rintro ⟨hy, hp⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      have h : y ∈ A i ∪ B i := hEq i ▸ (show y ∈ K i \ {p} from ⟨hi, hp⟩)
      rcases h with h | h
      · exact mem_iUnion.mpr ⟨(i, true), h⟩
      · exact mem_iUnion.mpr ⟨(i, false), h⟩
    · intro hy
      obtain ⟨⟨i, e⟩, he⟩ := mem_iUnion.mp hy
      have h : y ∈ A i ∪ B i := by
        cases e
        · exact Or.inr he
        · exact Or.inl he
      have hk : y ∈ K i \ {p} := hEq i ▸ h
      exact ⟨mem_iUnion.mpr ⟨i, hk.1⟩, hk.2⟩

end IGBlueprint.Lib.N30_1Puncture
