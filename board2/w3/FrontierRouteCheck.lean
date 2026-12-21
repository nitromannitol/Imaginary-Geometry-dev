import IGBlueprint.Lib.N23_1RightSpine

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N23_1

/-- An injective frontier traversal cannot move between two closed parts
before it reaches their unique common point. -/
theorem frontier_before_separator {F : ℝ → ℂ} {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hc : ContinuousOn F (Icc a c)) (hi : InjOn F (Icc a c))
    {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hcover : MapsTo F (Icc a c) (A ∪ B))
    (hmeet : A ∩ B ⊆ {F b}) (ha : F a ∈ A) :
    MapsTo F (Ico a b) (A \ B) := by
  have hs : Ico a b ⊆ Icc a c := fun _ hx => ⟨hx.1,hx.2.le.trans hbc⟩
  have hpre := isPreconnected_Ico.image F (hc.mono hs)
  have hsub : F '' Ico a b ⊆ A ∪ B := image_subset_iff.2 (hcover.mono_left hs)
  have hnon : (F '' Ico a b ∩ A).Nonempty := ⟨F a,⟨a,⟨le_rfl,hab⟩,rfl⟩,ha⟩
  intro x hx
  have hnot : F x ∉ B := by
    intro hxB
    obtain ⟨y,⟨v,hv,rfl⟩,hy⟩ := isPreconnected_closed_iff.1 hpre A B hA hB hsub hnon
      ⟨F x,⟨x,hx,rfl⟩,hxB⟩
    have he : F v = F b := hmeet hy
    exact hv.2.ne (hi (hs hv) ⟨hab.le,hbc⟩ he)
  exact ⟨(hcover (hs hx)).resolve_right hnot,hnot⟩

/-- The corresponding exclusion for the part of the traversal after
its separator, obtained by reversing the interval. -/
theorem frontier_after_separator {F : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hc : ContinuousOn F (Icc a c)) (hi : InjOn F (Icc a c))
    {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hcover : MapsTo F (Icc a c) (A ∪ B))
    (hmeet : A ∩ B ⊆ {F b}) (hc' : F c ∈ B) :
    MapsTo F (Ioc b c) (B \ A) := by
  let G := fun x : ℝ => F (-x)
  have hmap : MapsTo (fun x : ℝ => -x) (Icc (-c) (-a)) (Icc a c) := fun _ hx =>
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hG : ContinuousOn G (Icc (-c) (-a)) := hc.comp continuous_neg.continuousOn hmap
  have hGi : InjOn G (Icc (-c) (-a)) := by
    intro x hx y hy he
    have h := hi (hmap hx) (hmap hy) he
    linarith
  have hGmap : MapsTo G (Icc (-c) (-a)) (B ∪ A) := fun x hx => by
    rw [union_comm]; exact hcover (hmap hx)
  have hGmeet : B ∩ A ⊆ {G (-b)} := by simpa [G,inter_comm] using hmeet
  have hGstart : G (-c) ∈ B := by simpa [G] using hc'
  have h := frontier_before_separator (neg_lt_neg hbc) (neg_le_neg hab) hG hGi hB hA hGmap hGmeet hGstart
  intro x hx
  have hx' : -x ∈ Ico (-c) (-b) := ⟨neg_le_neg hx.2,neg_lt_neg hx.1⟩
  simpa [G] using h hx'

/-- An injective traversal whose endpoints are outside an attached branch
cannot enter the branch away from its unique attachment point. -/
theorem frontier_avoid_attached {F : ℝ → ℂ} {a c : ℝ} (hc : ContinuousOn F (Icc a c))
    (hi : InjOn F (Icc a c)) {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : MapsTo F (Icc a c) (A ∪ B)) {p : ℂ} (hmeet : A ∩ B ⊆ {p})
    (ha : F a ∈ B) (hc' : F c ∈ B) : MapsTo F (Icc a c) B := by
  intro x hx
  by_contra hn
  have hxA : F x ∈ A := (hcover hx).resolve_right hn
  have hleft : ∃ t ∈ Icc a x, F t = p ∧ p ∈ B := by
    have hsub : Icc a x ⊆ Icc a c := Icc_subset_Icc_right hx.2
    have hpc := isPreconnected_Icc.image F (hc.mono hsub)
    have hm := image_subset_iff.2 (hcover.mono_left hsub)
    obtain ⟨y,⟨t,ht,rfl⟩,hy⟩ := isPreconnected_closed_iff.1 hpc A B hA hB hm
      ⟨F x,⟨x,⟨hx.1,le_rfl⟩,rfl⟩,hxA⟩ ⟨F a,⟨a,⟨le_rfl,hx.1⟩,rfl⟩,ha⟩
    exact ⟨t,ht,hmeet hy,(hmeet hy : F t = p) ▸ hy.2⟩
  have hright : ∃ t ∈ Icc x c, F t = p := by
    have hsub : Icc x c ⊆ Icc a c := Icc_subset_Icc_left hx.1
    have hpc := isPreconnected_Icc.image F (hc.mono hsub)
    have hm := image_subset_iff.2 (hcover.mono_left hsub)
    obtain ⟨y,⟨t,ht,rfl⟩,hy⟩ := isPreconnected_closed_iff.1 hpc A B hA hB hm
      ⟨F x,⟨x,⟨le_rfl,hx.2⟩,rfl⟩,hxA⟩ ⟨F c,⟨c,⟨hx.2,le_rfl⟩,rfl⟩,hc'⟩
    exact ⟨t,ht,hmeet hy⟩
  obtain ⟨t,ht,htp,hpB⟩ := hleft
  obtain ⟨s,hs,hsp⟩ := hright
  have he := hi ⟨ht.1,ht.2.trans hx.2⟩ ⟨hx.1.trans hs.1,hs.2⟩ (htp.trans hsp.symm)
  have htx : t = x := le_antisymm ht.2 (by rw [he]; exact hs.1)
  exact hn (by rw [← htx,htp]; exact hpB)

/-- A uniformly bounded real cap and its integral translates are locally
finite. This makes the union of all the other slits a closed set. -/
theorem locallyFinite_deckArc {γ : ℝ → ℂ} {u C : ℝ}
    (hcap : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).re-u| ≤ C) :
    LocallyFinite (fun j : ℤ => deckArc γ j '' Icc 0 1) := by
  intro z
  refine ⟨ball z 1,ball_mem_nhds z one_pos,?_⟩
  let R := (|z.re|+|u|+C+1)/(2*π)
  apply (Set.finite_Icc (a := ⌊-R⌋) (b := ⌈R⌉)).subset
  intro k hk
  obtain ⟨w,⟨t,ht,rfl⟩,hw⟩ := hk
  have hdist : ‖deckArc γ k t-z‖ < 1 := mem_ball_iff_norm.1 hw
  have hreal : |(γ t).re+2*π*(k : ℝ)-z.re| < 1 := by
    have h := Complex.abs_re_le_norm (deckArc γ k t-z)
    simp only [deckArc,Complex.sub_re,Complex.add_re,Complex.ofReal_re] at h
    exact h.trans_lt hdist
  have hp : 0 < 2*π := by positivity
  have hr : |(k : ℝ)| ≤ R := by
    rw [abs_le]
    constructor
    · dsimp [R]
      rw [← neg_div,div_le_iff₀ hp]
      linarith [(abs_lt.1 hreal).1,(abs_le.1 (hcap t ht)).2,le_abs_self u,neg_le_abs z.re]
    · dsimp [R]
      apply (le_div_iff₀ hp).2
      linarith [(abs_lt.1 hreal).2,(abs_le.1 (hcap t ht)).1,le_abs_self z.re,neg_le_abs u]
  constructor
  · exact_mod_cast (Int.floor_le (-R)).trans (abs_le.1 hr).1
  · exact_mod_cast (abs_le.1 hr).2.trans (Int.le_ceil R)

/-- A continuous periodic spine with matching end translates is closed. -/
theorem isClosed_range_periodExtend {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 1))
    (hf : f 1 = f 0+(2*π : ℝ)) : IsClosed (range (periodExtend f)) := by
  have hcompact := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨M,hM⟩ := hcompact.isBounded.exists_norm_le
  have hcap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |(f t).re-0| ≤ M := by
    rw [sub_zero]
    exact (Complex.abs_re_le_norm _).trans (hM _ ⟨t,ht,rfl⟩)
  have he : range (periodExtend f) = ⋃ j : ℤ, deckArc f j '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact mem_iUnion.2 ⟨⌊x⌋,⟨Int.fract x,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,rfl⟩⟩
    · intro hz
      obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.1 hz
      exact ⟨(j : ℝ)+t,periodExtend_on hf j ht⟩
  rw [he]
  exact (locallyFinite_deckArc hcap).isClosed_iUnion fun j =>
    (isCompact_Icc.image_of_continuousOn (hc.add continuousOn_const)).isClosed

/-- A terminal slit meets the rest of the periodic spine precisely at
its own root. Both parts of this decomposition are closed. -/
theorem deckArc_split_closed {B γ : ℝ → ℂ} {a : ℤ → ℝ} {u C : ℝ}
    (hBc : IsClosed (range B)) (hγc : ContinuousOn γ (Icc 0 1))
    (hroot : ∀ j : ℤ, deckArc γ j 0 = B (a j))
    (hγB : ∀ j : ℤ, Disjoint (deckArc γ j '' Ioc 0 1) (range B))
    (hpair : Pairwise fun j k : ℤ => Disjoint (deckArc γ j '' Icc 0 1) (deckArc γ k '' Icc 0 1))
    (hcap : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).re-u| ≤ C) (j : ℤ) :
    let A := deckArc γ j '' Icc 0 1
    let R := range B ∪ ⋃ k : {k : ℤ // k ≠ j}, deckArc γ k.1 '' Icc 0 1
    IsClosed A ∧ IsClosed R ∧ SpineSet B (deckArc γ) = A ∪ R ∧
      A ∩ R = {deckArc γ j 0} := by
  let A := deckArc γ j '' Icc 0 1
  let R := range B ∪ ⋃ k : {k : ℤ // k ≠ j}, deckArc γ k.1 '' Icc 0 1
  have hcl (k : ℤ) : IsClosed (deckArc γ k '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (hγc.add continuousOn_const)).isClosed
  have hfin := (locallyFinite_deckArc hcap).comp_injective
    (show Function.Injective (fun k : {k : ℤ // k ≠ j} => k.1) from Subtype.val_injective)
  have hRc : IsClosed R := hBc.union (hfin.isClosed_iUnion fun k => hcl k.1)
  refine ⟨hcl j,hRc,?_,?_⟩
  · ext z
    constructor
    · rintro (hz | hz)
      · exact Or.inr (Or.inl hz)
      · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
        by_cases he : k = j
        · exact Or.inl (he ▸ hk)
        · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨k,he⟩,hk⟩))
    · rintro (hz | hz)
      · exact Or.inr (mem_iUnion.2 ⟨j,hz⟩)
      · rcases hz with hz | hz
        · exact Or.inl hz
        · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
          exact Or.inr (mem_iUnion.2 ⟨k.1,hk⟩)
  · apply Subset.antisymm
    · rintro z ⟨⟨t,ht,rfl⟩,hz⟩
      by_cases ht0 : t = 0
      · simp [ht0]
      · rcases hz with hz | hz
        · exact (Set.disjoint_left.1 (hγB j) ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩,rfl⟩ hz).elim
        · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
          exact (Set.disjoint_left.1 (hpair k.2.symm) ⟨t,ht,rfl⟩ hk).elim
    · rintro z rfl
      exact ⟨⟨0,by norm_num,rfl⟩,Or.inl ⟨a j,(hroot j).symm⟩⟩

/-- When the force is read at a terminal slit root, injectivity of the
frontier interval transports its two sides into the slit and the rest
of the graph with strict separation from the root. -/
theorem frontier_slit_force_separator {F : ℝ → ℂ} {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hc : ContinuousOn F (Icc x z)) (hi : InjOn F (Icc x z))
    {B γ : ℝ → ℂ} {a : ℤ → ℝ} {u C : ℝ}
    (hBc : IsClosed (range B)) (hγc : ContinuousOn γ (Icc 0 1))
    (hroot : ∀ j : ℤ, deckArc γ j 0 = B (a j))
    (hγB : ∀ j : ℤ, Disjoint (deckArc γ j '' Ioc 0 1) (range B))
    (hpair : Pairwise fun j k : ℤ => Disjoint (deckArc γ j '' Icc 0 1) (deckArc γ k '' Icc 0 1))
    (hcap : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).re-u| ≤ C) (j : ℤ)
    (hcover : MapsTo F (Icc x z) (SpineSet B (deckArc γ)))
    (hstart : F x = deckArc γ j 1) (hforce : F y = deckArc γ j 0)
    (hend : F z = deckArc γ (j+1) 1) :
    let A := deckArc γ j '' Icc 0 1
    let R := range B ∪ ⋃ k : {k : ℤ // k ≠ j}, deckArc γ k.1 '' Icc 0 1
    MapsTo F (Ico x y) (A \ R) ∧ MapsTo F (Ioc y z) (R \ A) := by
  let A := deckArc γ j '' Icc 0 1
  let R := range B ∪ ⋃ k : {k : ℤ // k ≠ j}, deckArc γ k.1 '' Icc 0 1
  obtain ⟨hA,hR,he,hm⟩ := deckArc_split_closed hBc hγc hroot hγB hpair hcap j
  rw [he] at hcover
  rw [← hforce] at hm
  have hx : F x ∈ A := by rw [hstart]; exact ⟨1,by norm_num,rfl⟩
  have hz : F z ∈ R := by
    rw [hend]
    exact Or.inr (mem_iUnion.2 ⟨⟨j+1,by omega⟩,⟨1,by norm_num,rfl⟩⟩)
  exact ⟨frontier_before_separator hxy hyz.le hc hi hA hR hcover hm.le hx,
    frontier_after_separator hxy.le hyz hc hi hA hR hcover hm.le hz⟩

end IGBlueprint.Lib.N23_1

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
#print axioms IGBlueprint.Lib.N23_1.isClosedMap_periodExtend
#print axioms IGBlueprint.Lib.N23_1.frontier_two_slits_only
#print axioms IGBlueprint.Lib.N23_1.frontier_between_roots
