import IGBlueprint.Lib.N23_1FrontierSeparator

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N23_1

/-- A periodic spine maps every closed subset of its parameter line to
a closed set. Compact restrictions on each period have locally finite
images by the real deck translation. -/
theorem isClosedMap_periodExtend {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 1))
    (hf : f 1 = f 0+(2*π : ℝ)) : IsClosedMap (periodExtend f) := by
  intro S hS
  let P (j : ℤ) := Icc (0 : ℝ) 1 ∩ (fun r : ℝ => (j : ℝ)+r) ⁻¹' S
  have hP (j : ℤ) : IsCompact (P j) := isCompact_Icc.inter_right
    (hS.preimage (continuous_const.add continuous_id))
  have hcompact := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨M,hM⟩ := hcompact.isBounded.exists_norm_le
  have hcap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |(f t).re-0| ≤ M := by
    rw [sub_zero]
    exact (Complex.abs_re_le_norm _).trans (hM _ ⟨t,ht,rfl⟩)
  have he : periodExtend f '' S = ⋃ j : ℤ, deckArc f j '' P j := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine mem_iUnion.2 ⟨⌊x⌋,⟨Int.fract x,⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩,rfl⟩⟩
      change (⌊x⌋ : ℝ)+Int.fract x ∈ S
      rw [Int.floor_add_fract]
      exact hx
    · intro hz
      obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.1 hz
      exact ⟨(j : ℝ)+t,ht.2,periodExtend_on hf j ht.1⟩
  rw [he]
  exact ((locallyFinite_deckArc hcap).subset fun j => image_mono inter_subset_left).isClosed_iUnion
    fun j => ((hP j).image_of_continuousOn ((hc.add continuousOn_const).mono inter_subset_left)).isClosed

/-- A simple traversal of a periodic spine with attached slits, joining
two distinct terminal tips, avoids every other slit off the spine. -/
theorem frontier_two_slits_only {F : ℝ → ℂ} {x z : ℝ}
    (hc : ContinuousOn F (Icc x z)) (hi : InjOn F (Icc x z))
    {B γ : ℝ → ℂ} {a : ℤ → ℝ} {u C : ℝ}
    (hBc : IsClosed (range B)) (hγc : ContinuousOn γ (Icc 0 1))
    (hroot : ∀ j : ℤ, deckArc γ j 0 = B (a j))
    (hγB : ∀ j : ℤ, Disjoint (deckArc γ j '' Ioc 0 1) (range B))
    (hpair : Pairwise fun j k : ℤ => Disjoint (deckArc γ j '' Icc 0 1) (deckArc γ k '' Icc 0 1))
    (hcap : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).re-u| ≤ C) {j l : ℤ} (hjl : j ≠ l)
    (hcover : MapsTo F (Icc x z) (SpineSet B (deckArc γ)))
    (hstart : F x = deckArc γ j 1) (hend : F z = deckArc γ l 1) :
    MapsTo F (Icc x z) (range B ∪ deckArc γ j '' Icc 0 1 ∪ deckArc γ l '' Icc 0 1) := by
  intro t ht
  rcases hcover ht with h | h
  · exact Or.inl (Or.inl h)
  · obtain ⟨k,hk⟩ := mem_iUnion.1 h
    by_cases hkj : k = j
    · exact Or.inl (Or.inr (hkj ▸ hk))
    by_cases hkl : k = l
    · exact Or.inr (hkl ▸ hk)
    obtain ⟨hA,hR,he,hm⟩ := deckArc_split_closed hBc hγc hroot hγB hpair hcap k
    have ha : F x ∈ range B ∪ ⋃ i : {i : ℤ // i ≠ k}, deckArc γ i.1 '' Icc 0 1 := by
      rw [hstart]
      exact Or.inr (mem_iUnion.2 ⟨⟨j,Ne.symm hkj⟩,⟨1,by norm_num,rfl⟩⟩)
    have hz : F z ∈ range B ∪ ⋃ i : {i : ℤ // i ≠ k}, deckArc γ i.1 '' Icc 0 1 := by
      rw [hend]
      exact Or.inr (mem_iUnion.2 ⟨⟨l,Ne.symm hkl⟩,⟨1,by norm_num,rfl⟩⟩)
    have hcover' := frontier_avoid_attached hc hi hA hR (he ▸ hcover) hm.le ha hz ht
    have hroot' : F t = deckArc γ k 0 := hm.le ⟨hk,hcover'⟩
    exact Or.inl (Or.inl ⟨a k,(hroot k).symm.trans hroot'.symm⟩)

/-- An injective path traveling between two terminal slits uses only the
portion of the spine between their attachment coordinates. -/
theorem frontier_between_roots {F : ℝ → ℂ} {x z : ℝ}
    (hc : ContinuousOn F (Icc x z)) (hi : InjOn F (Icc x z))
    {B γ : ℝ → ℂ} {a : ℤ → ℝ}
    (hBc : IsClosedMap B) (hBi : Function.Injective B) (hγc : ContinuousOn γ (Icc 0 1))
    (hroot : ∀ j : ℤ, deckArc γ j 0 = B (a j))
    (hγB : ∀ j : ℤ, Disjoint (deckArc γ j '' Ioc 0 1) (range B))
    {j l : ℤ} (hjl : a j ≤ a l)
    (hcover : MapsTo F (Icc x z) (range B ∪ deckArc γ j '' Icc 0 1 ∪ deckArc γ l '' Icc 0 1))
    (hstart : F x = deckArc γ j 1) (hend : F z = deckArc γ l 1) :
    MapsTo F (Icc x z) (B '' Icc (a j) (a l) ∪ deckArc γ j '' Icc 0 1 ∪ deckArc γ l '' Icc 0 1) := by
  let A := deckArc γ j '' Icc 0 1
  let C := deckArc γ l '' Icc 0 1
  have hA : IsClosed A := (isCompact_Icc.image_of_continuousOn (hγc.add continuousOn_const)).isClosed
  have hC : IsClosed C := (isCompact_Icc.image_of_continuousOn (hγc.add continuousOn_const)).isClosed
  have hsplit (s : ℝ) : range B = B '' Iic s ∪ B '' Ici s := by
    rw [← image_union,Iic_union_Ici,image_univ]
  have hmeet (k : ℤ) {r : ℝ} {w : ℂ} (hw : w ∈ deckArc γ k '' Icc 0 1) (hwB : B r = w) : r = a k := by
    obtain ⟨t,ht,he⟩ := hw
    by_cases ht0 : t = 0
    · rw [ht0,hroot] at he
      exact hBi (hwB.trans he.symm)
    · exact (Set.disjoint_left.1 (hγB k) ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩,he⟩ ⟨r,hwB⟩).elim
  have hleft : MapsTo F (Icc x z) (B '' Ici (a j) ∪ A ∪ C) := by
    have hm : (B '' Iic (a j)) ∩ (B '' Ici (a j) ∪ A ∪ C) ⊆ {B (a j)} := by
      rintro w ⟨⟨r,hr,rfl⟩,hw⟩
      rcases hw with (⟨s,hs,he⟩ | hw) | hw
      · have hrs := hBi he
        exact congrArg B (le_antisymm hr (by rwa [hrs] at hs))
      · exact congrArg B (hmeet j hw rfl)
      · have hr' := hmeet l hw rfl
        exact congrArg B (le_antisymm hr (by rw [hr']; exact hjl))
    have hcover' : MapsTo F (Icc x z) (B '' Iic (a j) ∪ (B '' Ici (a j) ∪ A ∪ C)) := by
      rw [← union_assoc,← union_assoc,← hsplit]
      exact hcover
    apply frontier_avoid_attached hc hi (hBc _ isClosed_Iic) (((hBc _ isClosed_Ici).union hA).union hC) hcover' hm
    · rw [hstart]; exact Or.inl (Or.inr ⟨1,by norm_num,rfl⟩)
    · rw [hend]; exact Or.inr ⟨1,by norm_num,rfl⟩
  have hright : MapsTo F (Icc x z) (B '' Iic (a l) ∪ A ∪ C) := by
    have hm : (B '' Ici (a l)) ∩ (B '' Iic (a l) ∪ A ∪ C) ⊆ {B (a l)} := by
      rintro w ⟨⟨r,hr,rfl⟩,hw⟩
      rcases hw with (⟨s,hs,he⟩ | hw) | hw
      · have hrs := hBi he
        exact congrArg B (le_antisymm (by rwa [hrs] at hs) hr)
      · have hr' := hmeet j hw rfl
        exact congrArg B (le_antisymm (by rw [hr']; exact hjl) hr)
      · exact congrArg B (hmeet l hw rfl)
    have hcover' : MapsTo F (Icc x z) (B '' Ici (a l) ∪ (B '' Iic (a l) ∪ A ∪ C)) := by
      rw [← union_assoc,← union_assoc,union_comm (B '' Ici (a l)),← hsplit]
      exact hcover
    apply frontier_avoid_attached hc hi (hBc _ isClosed_Ici) (((hBc _ isClosed_Iic).union hA).union hC) hcover' hm
    · rw [hstart]; exact Or.inl (Or.inr ⟨1,by norm_num,rfl⟩)
    · rw [hend]; exact Or.inr ⟨1,by norm_num,rfl⟩
  intro t ht
  rcases hleft ht with (⟨r,hr,he⟩ | h) | h
  · rcases hright ht with (⟨s,hs,he'⟩ | h) | h
    · have hrs : r = s := hBi (he.trans he'.symm)
      exact Or.inl (Or.inl ⟨r,⟨hr,by rwa [hrs]⟩,he⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end IGBlueprint.Lib.N23_1
