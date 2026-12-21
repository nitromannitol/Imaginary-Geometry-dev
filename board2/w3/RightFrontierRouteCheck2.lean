import IGBlueprint.Lib.N23_1RightSpine
import IGBlueprint.Lib.N23_1FrontierInjective
import IGBlueprint.Lib.N23_1LastContact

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

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

/-- A deck translation leaves the actual exponential projection fixed. -/
theorem cover_exp_add_deck (z : ℂ) (j : ℤ) :
    Complex.exp (Complex.I*(z+(2*π*(j : ℝ) : ℝ))) = Complex.exp (Complex.I*z) := by
  rw [show Complex.I*(z+(2*π*(j : ℝ) : ℝ)) = Complex.I*z+(j : ℂ)*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- The spine segment between adjacent terminal roots traverses the
untouched real interval and then the next pre-contact strand. -/
theorem rightSpine_segment_eq {γ : ℝ → ℂ} {u a : ℝ} (hγ : IsArcFrom γ (u : ℂ) (a : ℂ))
    (ha : a < u+2*π) (j : ℤ) :
    rightSpine γ u a '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2) =
      Complex.ofReal '' Icc (a+2*π*j) (u+2*π*(j+1)) ∪ arc (deckArc γ (j+1)) := by
  let σ := InteractingSLE.Sec5.Prop51Tgt.realArc a (u+2*π)
  let f := InteractingSLE.Sec6.arcJoin γ σ
  have hσ := InteractingSLE.Sec5.Prop51Tgt.isArcFrom_realArc ha.ne
  change IsArcFrom σ (a : ℂ) (u+2*π : ℝ) at hσ
  have hmatch : γ 1 = σ 0 := hγ.2.2.2.trans hσ.2.2.1.symm
  have hf : f 1 = f 0+(2*π : ℝ) := by
    unfold f
    rw [InteractingSLE.Sec6.arcJoin_one,InteractingSLE.Sec6.arcJoin_zero,
      hσ.2.2.2,hγ.2.2.1,Complex.ofReal_add]
  have hread (k : ℤ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      rightSpine γ u a ((k : ℝ)+r) = f r+(2*π*(k : ℝ) : ℝ) := periodExtend_on hf k hr
  have hleft {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2)) : f r = γ (2*r) :=
    InteractingSLE.Sec6.arcJoin_eqOn_left hr
  have hright {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 1) : f r = σ (2*r-1) :=
    InteractingSLE.Sec6.arcJoin_eqOn_right hmatch hr
  have hσimg : arc σ = Complex.ofReal '' Icc a (u+2*π) := arc_realArc_of_lt ha
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases hx' : x ≤ (j : ℝ)+1
    · let r := x-j
      have hr : r ∈ Icc (1/2 : ℝ) 1 := ⟨by dsimp [r]; linarith [hx.1],by dsimp [r]; linarith⟩
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1],hr.2⟩
      have hex : x = (j : ℝ)+r := by dsimp [r]; ring
      rw [hex,hread j r hr',hright hr]
      have hm : σ (2*r-1) ∈ arc σ := ⟨_,⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩
      rw [hσimg] at hm
      obtain ⟨b,hb,hbe⟩ := hm
      apply Or.inl
      refine ⟨b+2*π*j,⟨by linarith [hb.1],?_⟩,?_⟩
      · push_cast; linarith [hb.2]
      · rw [Complex.ofReal_add,hbe]
    · let r := x-((j+1 : ℤ) : ℝ)
      have hr : r ∈ Icc (0 : ℝ) (1/2) := by
        dsimp [r]
        push_cast at hx' ⊢
        exact ⟨by linarith [not_le.1 hx'],by push_cast at hx; linarith [hx.2]⟩
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
      have hex : x = ((j+1 : ℤ) : ℝ)+r := by dsimp [r]; ring
      rw [hex,hread (j+1) r hr',hleft hr]
      exact Or.inr ⟨2*r,⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩
  · rintro (⟨b,hb,rfl⟩ | ⟨t,ht,rfl⟩)
    · let v := b-2*π*j
      have hv : v ∈ Icc a (u+2*π) := ⟨by dsimp [v]; linarith [hb.1],by dsimp [v]; push_cast at hb; linarith [hb.2]⟩
      have hm : (v : ℂ) ∈ arc σ := by rw [hσimg]; exact ⟨v,hv,rfl⟩
      obtain ⟨t,ht,hte⟩ := hm
      let r := (t+1)/2
      have hr : r ∈ Icc (1/2 : ℝ) 1 := ⟨by dsimp [r]; linarith [ht.1],by dsimp [r]; linarith [ht.2]⟩
      refine ⟨(j : ℝ)+r,⟨by linarith [hr.1],by push_cast; linarith [hr.2]⟩,?_⟩
      rw [hread j r ⟨by linarith [hr.1],hr.2⟩,hright hr,
        show 2*r-1=t by dsimp [r]; ring,hte]
      dsimp [v]
      push_cast
      ring
    · let r := t/2
      have hr : r ∈ Icc (0 : ℝ) (1/2) := ⟨by dsimp [r]; linarith [ht.1],by dsimp [r]; linarith [ht.2]⟩
      refine ⟨((j+1 : ℤ) : ℝ)+r,⟨by push_cast; linarith [hr.1],by linarith [hr.2]⟩,?_⟩
      rw [hread (j+1) r ⟨hr.1,by linarith [hr.2]⟩,hleft hr,
        show 2*r=t by dsimp [r]; ring]
      rfl

/-- For the actual rightward-contact small radial window, the local
inverse cover chart is injective on every interval between
consecutive lifted driving points at its end. -/
theorem radialCoverInv_right_frontier_route {W : Angle} {T τ : ℝ≥0} (hW : Continuous W)
    (hg : ∀ t ≤ T, diskGenerated W t) (hτ : 0 < τ) (hτT : τ < T)
    (hc : ContinuousOn (radialTip W) (Icc 0 T)) (hL : ContinuousOn (radialCoverTip W) (Icc 0 T))
    (hi : InjOn (radialTip W) (Icc 0 T))
    (hτreal : (radialCoverTip W τ).im = 0)
    (hτright : W 0 < (radialCoverTip W τ).re)
    (hcap : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4)
    (hreal : ∀ t ≤ τ, (radialCoverTip W t).im = 0 → (radialCoverTip W t).re ∈ Icc (W 0) (radialCoverTip W τ).re)
    (hTail : ∀ t ∈ Ioc τ T, 0 < (radialCoverTip W t).im)
    (hphys : ∀ t ≤ τ, dist (radialTip W t) (cis (W 0)) < 1/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε) (j : ℤ) :
    let L := radialCoverTip W
    let γ := InteractingSLE.Sec7.segArc L 0 τ
    let η := InteractingSLE.Sec7.segArc L τ T
    let B := rightSpine γ (W 0) (L τ).re
    let F := fun r : ℝ => radialCoverInv W T r
    let x := W T+2*π*(j : ℝ)
    let z := W T+2*π*((j+1 : ℤ) : ℝ)
    let A := deckArc η j '' Icc 0 1
    let C := deckArc η (j+1) '' Icc 0 1
    let S := B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)
    InjOn F (Icc x z) ∧ MapsTo F (Icc x z) (S ∪ A ∪ C) ∧
      ∀ v ∈ Ioo x z, F v = deckArc η j 0 →
        MapsTo F (Ico x v) (A \ (S ∪ C)) ∧ MapsTo F (Ioc v z) ((S ∪ C) \ A) := by
  let u := W 0
  let a := (radialCoverTip W τ).re
  let L := radialCoverTip W
  have hLinj : InjOn L (Icc 0 T) := by
    intro r hr s hs he
    apply hi hr hs
    change radialCoverTip W r = radialCoverTip W s at he
    rw [←radialCoverTip_exp hW (hg r hr.2),←radialCoverTip_exp hW (hg s hs.2),he]
  let γ := InteractingSLE.Sec7.segArc L 0 τ
  let η := InteractingSLE.Sec7.segArc L τ T
  have hsub₁ : Icc 0 τ ⊆ Icc (0 : ℝ≥0) T := Icc_subset_Icc_right hτT.le
  have hsub₂ : Icc τ T ⊆ Icc (0 : ℝ≥0) T := Icc_subset_Icc_left zero_le
  have hγ := InteractingSLE.Sec7.isArcFrom_segArc hτ (hL.mono hsub₁) (hLinj.mono hsub₁)
  have hη := InteractingSLE.Sec7.isArcFrom_segArc hτT (hL.mono hsub₂) (hLinj.mono hsub₂)
  have hzero : L 0 = (u : ℂ) := radialCoverTip_zero hW (hg 0 zero_le)
  have hτa : L τ = (a : ℂ) := Complex.ext (by simp [a,L]) (by simpa [L] using hτreal)
  change IsArcFrom γ (L 0) (L τ) at hγ
  change IsArcFrom η (L τ) (L T) at hη
  rw [hzero,hτa] at hγ
  rw [hτa] at hη
  have hγimg : arc γ = L '' Icc 0 τ := InteractingSLE.Sec7.arc_segArc hτ.le
  have hηimg : arc η = L '' Icc τ T := InteractingSLE.Sec7.arc_segArc hτT.le
  have hγread (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : γ v = L (InteractingSLE.Sec7.segParam 0 τ v) := rfl
  have hηread (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : η v = L (InteractingSLE.Sec7.segParam τ T v) := rfl
  have hγηcap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      |(γ v).re-u| < π/4 ∧ |(η v).re-u| < π/4 := by
    rw [hγread v hv,hηread v hv]
    exact ⟨hcap _ ((InteractingSLE.Sec7.segParam_mem_Icc hτ.le hv).2.trans hτT.le),
      hcap _ (InteractingSLE.Sec7.segParam_mem_Icc hτT.le hv).2⟩
  have hγreal (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hre : (γ v).im = 0) : (γ v).re ∈ Icc u a := by
    rw [hγread v hv] at hre ⊢
    exact hreal _ (InteractingSLE.Sec7.segParam_mem_Icc hτ.le hv).2 hre
  have hηinter (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) : InteractingSLE.Sec7.segParam τ T v ∈ Ioc τ T := by
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le,hv.2⟩
    have hs := InteractingSLE.Sec7.segParam_mem_Icc hτT.le hv'
    refine ⟨lt_of_le_of_ne hs.1 ?_,hs.2⟩
    intro he
    have hj := InteractingSLE.Sec7.injOn_segParam hτT (left_mem_Icc.2 (by norm_num)) hv'
      (by rwa [InteractingSLE.Sec7.segParam_zero])
    exact hv.1.ne' hj.symm
  have hηH (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) : 0 < (η v).im := by
    rw [hηread v ⟨hv.1.le,hv.2⟩]
    exact hTail _ (hηinter v hv)
  have hdisj : Disjoint (arc γ) (η '' Ioc 0 1) := by
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨v,hv,rfl⟩
    rw [hγimg] at hz
    obtain ⟨r,hr,he⟩ := hz
    have hs := hηinter v hv
    have he' : L r = L (InteractingSLE.Sec7.segParam τ T v) := he
    exact (not_le_of_gt hs.1) ((hLinj (hsub₁ hr) ⟨zero_le,hs.2⟩ he') ▸ hr.2)
  obtain ⟨hBc,hBi,hBL,hBR,hroot,hγB,hpair,hBimg⟩ := rightSpine_geometry hτright hγ hη
    (fun v hv => (hγηcap v hv).1) (fun v hv => (hγηcap v hv).2) hγreal hηH hdisj
  let B := rightSpine γ u a
  let E₀ := radialTip W '' Icc 0 T ∪ cis '' Icc a (u+2*π)
  have hcis : Continuous cis := by unfold cis; exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hE₀c : IsClosed E₀ := ((isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hcis.continuousOn)).isClosed
  have hE₀d : E₀ ⊆ closure D := by
    rintro _ (⟨r,hr,rfl⟩ | ⟨v,hv,rfl⟩)
    · exact RadSew.tip_mem_closure hW (hg r hr.2)
    · exact RadSew.mem_closure_D_cis _
  have hθ : a < u+π := by
    have hh := (abs_lt.1 (hcap τ hτT.le)).2
    dsimp [a,u]
    linarith [Real.pi_pos]
  have horder (r : ℝ≥0) (hr : r ≤ τ) (hcircle : radialTip W r ∈ circle) : radialTip W r ∈ cis '' Icc u a := by
    have hg' := hg r (hr.trans hτT.le)
    have hrreal := cover_real_of_radial_circle hW hg' hcircle
    refine ⟨(L r).re,hreal r hr hrreal,?_⟩
    exact (radialTip_eq_cis_of_cover_real hW hg' hrreal).symm
  obtain ⟨-,hfront⟩ := radial_right_contact_frontier hW hτ (fun r hr => hg r (hr.trans hτT.le))
    (hc.mono hsub₁) (hi.mono hsub₁) (radialTip_at_zero (hg 0 zero_le))
    (radialTip_eq_cis_of_cover_real hW (hg τ hτT.le) hτreal) hτright hθ horder hphys
  obtain ⟨hfr,hED⟩ := radialFrontier_subset_last_contact hW (hg τ hτT.le) (hg T le_rfl) hτT.le hc
  have hE₀fr : frontier (radialDomain W T) ⊆ E₀ := fun z hz => by
    rcases hfr hz with hz | hz
    · rw [hfront] at hz
      rcases hz with ⟨r,hr,rfl⟩ | hz
      · exact Or.inl ⟨r,hsub₁ hr,rfl⟩
      · exact Or.inr hz
    · exact Or.inl hz
  have hE₀U : E₀ ⊆ (radialDomain W T)ᶜ := fun z hz => by
    rcases hz with hz | hz
    · exact hED (Or.inr hz)
    · apply hED
      exact Or.inl (by rw [hfront]; exact Or.inr hz)
  have hE : SpineSet B (deckArc η) = {z | Complex.exp (Complex.I*z) ∈ E₀} := by
    ext z
    constructor
    · rintro (hz | hz)
      · rw [hBimg] at hz
        obtain ⟨k,hk⟩ := mem_iUnion.1 hz
        rcases hk with ⟨v,hv,rfl⟩ | ⟨b,hb,rfl⟩
        · change Complex.exp (Complex.I*(γ v+(2*π*(k : ℝ) : ℝ))) ∈ E₀
          rw [cover_exp_add_deck]
          have hmem : γ v ∈ arc γ := ⟨v,hv,rfl⟩
          rw [hγimg] at hmem
          obtain ⟨r,hr,he⟩ := hmem
          rw [←he,radialCoverTip_exp hW (hg r (hr.2.trans hτT.le))]
          exact Or.inl ⟨r,hsub₁ hr,rfl⟩
        · let v := b-2*π*k
          have hv : v ∈ Icc a (u+2*π) := ⟨by dsimp [v]; linarith [hb.1],by dsimp [v]; linarith [hb.2]⟩
          have he : (b : ℂ) = (v : ℂ)+(2*π*(k : ℝ) : ℝ) := by dsimp [v]; push_cast; ring
          change Complex.exp (Complex.I*(b : ℂ)) ∈ E₀
          rw [he,cover_exp_add_deck,show Complex.exp (Complex.I*(v : ℂ)) = cis v by unfold cis; rw [mul_comm]]
          exact Or.inr ⟨v,hv,rfl⟩
      · obtain ⟨k,v,hv,rfl⟩ := mem_iUnion.1 hz
        change Complex.exp (Complex.I*(η v+(2*π*(k : ℝ) : ℝ))) ∈ E₀
        rw [cover_exp_add_deck]
        have hmem : η v ∈ arc η := ⟨v,hv,rfl⟩
        rw [hηimg] at hmem
        obtain ⟨r,hr,he⟩ := hmem
        rw [←he,radialCoverTip_exp hW (hg r hr.2)]
        exact Or.inl ⟨r,hsub₂ hr,rfl⟩
    · intro hz
      change Complex.exp (Complex.I*z) ∈ E₀ at hz
      rcases hz with ⟨r,hr,he⟩ | ⟨v,hv,he⟩
      · obtain ⟨k,hk⟩ := deck_eq_of_cover_exp_eq (he.symm.trans (radialCoverTip_exp hW (hg r hr.2)).symm)
        rw [hk]
        rcases le_or_gt r τ with h | h
        · apply Or.inl
          rw [hBimg]
          have hmem : L r ∈ arc γ := by rw [hγimg]; exact ⟨r,⟨hr.1,h⟩,rfl⟩
          obtain ⟨v,hv,he⟩ := hmem
          exact mem_iUnion.2 ⟨k,Or.inl ⟨v,hv,by change γ v+_ = L r+_; rw [he]; push_cast; rfl⟩⟩
        · apply Or.inr
          have hmem : L r ∈ arc η := by rw [hηimg]; exact ⟨r,⟨h.le,hr.2⟩,rfl⟩
          obtain ⟨v,hv,he⟩ := hmem
          exact mem_iUnion.2 ⟨k,⟨v,hv,by change η v+_ = L r+_; rw [he]; push_cast; rfl⟩⟩
      · have hproj : Complex.exp (Complex.I*(v : ℂ)) = cis v := by unfold cis; rw [mul_comm]
        obtain ⟨k,hk⟩ := deck_eq_of_cover_exp_eq (he.symm.trans hproj.symm)
        rw [hk]
        apply Or.inl
        rw [hBimg]
        refine mem_iUnion.2 ⟨k,Or.inr ⟨v+2*π*k,⟨by linarith [hv.1],by linarith [hv.2]⟩,?_⟩⟩
        push_cast
        rfl
  have htip (k : ℤ) : radialCoverInv W T (W T+2*π*(k : ℝ) : ℝ) = deckArc η k 1 := by
    push_cast
    rw [(radialCoverInv_spec hW (hg T le_rfl)).2.2.2.2.2.2]
    change L T+_ = η 1+_
    rw [hη.2.2.2]
    push_cast
    rfl
  have hInj := radialCoverInv_injOn_between_tips hW (hg T le_rfl) hε hnear hBc hBi hBL hBR
    (fun k => (hη.1.add continuousOn_const))
    (fun k r hr s hs he => hη.2.1 hr hs (add_right_cancel he)) hroot
    (by intro k l he; exact_mod_cast (show (k : ℝ) = l by linarith)) hγB hpair hE₀c hE₀d hE₀fr hE₀U hE htip j

  let F := fun r : ℝ => radialCoverInv W T r
  let x := W T+2*π*(j : ℝ)
  let z := W T+2*π*((j+1 : ℤ) : ℝ)
  let A := deckArc η j '' Icc 0 1
  let C := deckArc η (j+1) '' Icc 0 1
  let S := B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)
  have hroot' (k : ℤ) : deckArc η k 0 = B ((k : ℝ)+1/2) := hroot k
  let f := InteractingSLE.Sec6.arcJoin γ (InteractingSLE.Sec5.Prop51Tgt.realArc a (u+2*π))
  have hγσ : IsArcFrom f (u : ℂ) (u+2*π : ℝ) := by
    have hσ := InteractingSLE.Sec5.Prop51Tgt.isArcFrom_realArc (show a ≠ u+2*π by linarith [hθ,Real.pi_pos])
    apply InteractingSLE.Sec7.isArcFrom_arcJoin hγ hσ
    intro q hq
    rw [arc_realArc_of_lt (show a < u+2*π by linarith [hθ,Real.pi_pos])] at hq
    obtain ⟨b,hb,hbz⟩ := hq.2
    obtain ⟨t,ht,rfl⟩ := hq.1
    have hre := hγreal t ht (by rw [← hbz,Complex.ofReal_im])
    have he : (γ t).re = b := by rw [←hbz,Complex.ofReal_re]
    have hba : b = a := by linarith [hb.1,hre.2]
    rw [hba] at hbz
    exact hbz.symm
  have hper : f 1 = f 0+(2*π : ℝ) := by rw [hγσ.2.2.1,hγσ.2.2.2,Complex.ofReal_add]
  have hBclosed : IsClosedMap B := isClosedMap_periodExtend hγσ.1 hper
  have hBc' := hBclosed _ isClosed_univ
  rw [image_univ] at hBc'
  have hF (r : ℝ) : F r ∈ SpineSet B (deckArc η) := by
    have he := (radialCoverInv_spec hW (hg T le_rfl)).2.2.2.2.2.1 (r : ℂ) (by simp)
    rw [show Complex.exp (Complex.I*(r : ℂ)) = cis r by unfold cis; rw [mul_comm]] at he
    rw [hE]
    change Complex.exp (Complex.I*F r) ∈ E₀
    rw [he]
    exact hE₀fr (radialInv_circle_mem_frontier hW (hg T le_rfl) (mem_sphere_zero_iff_norm.2 (norm_cis _)))
  have hFc : Continuous F := by
    apply (radialCoverInv_spec hW (hg T le_rfl)).1.comp_continuous Complex.continuous_ofReal
    intro r
    simp
  have hFcover : MapsTo F (Icc x z) (SpineSet B (deckArc η)) := fun r _ => hF r
  have hstart : F x = deckArc η j 1 := htip j
  have hend : F z = deckArc η (j+1) 1 := htip (j+1)
  have hInj' : InjOn F (Icc x z) := by
    dsimp [F,x,z]
    push_cast
    exact hInj
  have hηcap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : |(η v).re-u| ≤ π/4 := (hγηcap v hv).2.le
  have hroute := frontier_two_slits_only hFc.continuousOn hInj' hBc' hη.1 hroot' hγB hpair hηcap
    (show j ≠ j+1 by omega) hFcover hstart hend
  have hroute' : MapsTo F (Icc x z) (S ∪ A ∪ C) := by
    apply frontier_between_roots hFc.continuousOn hInj' hBclosed hBi hη.1 hroot' hγB
      (show (j : ℝ)+1/2 ≤ ((j+1 : ℤ) : ℝ)+1/2 by push_cast; linarith) hroute hstart hend
  refine ⟨hInj',hroute',?_⟩
  intro v hv hvroot
  obtain ⟨hleft,hright⟩ := frontier_slit_force_separator hv.1 hv.2 hFc.continuousOn hInj' hBc' hη.1 hroot' hγB hpair hηcap j hFcover hstart hvroot hend
  refine ⟨?_,?_⟩
  · intro r hr
    refine ⟨(hleft hr).1,?_⟩
    rintro (hS | hC)
    · exact (hleft hr).2 (Or.inl (image_subset_range _ _ hS))
    · exact (hleft hr).2 (Or.inr (mem_iUnion.2 ⟨⟨j+1,by omega⟩,hC⟩))
  intro r hr
  have hR := hright hr
  have hroute_r := hroute' ⟨hv.1.le.trans hr.1.le,hr.2⟩
  refine ⟨?_,hR.2⟩
  rcases hroute_r with (hS | hA) | hC
  · exact Or.inl hS
  · exact (hR.2 hA).elim
  · exact Or.inr hC

/-- The interval injectivity projection of the rightward frontier route. -/
theorem radialCoverInv_right_frontier_injective {W : Angle} {T τ : ℝ≥0} (hW : Continuous W)
    (hg : ∀ t ≤ T, diskGenerated W t) (hτ : 0 < τ) (hτT : τ < T)
    (hc : ContinuousOn (radialTip W) (Icc 0 T)) (hL : ContinuousOn (radialCoverTip W) (Icc 0 T))
    (hi : InjOn (radialTip W) (Icc 0 T))
    (hτreal : (radialCoverTip W τ).im = 0)
    (hτright : W 0 < (radialCoverTip W τ).re)
    (hcap : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4)
    (hreal : ∀ t ≤ τ, (radialCoverTip W t).im = 0 → (radialCoverTip W t).re ∈ Icc (W 0) (radialCoverTip W τ).re)
    (hTail : ∀ t ∈ Ioc τ T, 0 < (radialCoverTip W t).im)
    (hphys : ∀ t ≤ τ, dist (radialTip W t) (cis (W 0)) < 1/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε) (j : ℤ) :
    InjOn (fun r : ℝ => radialCoverInv W T r) (Icc (W T+2*π*j) (W T+2*π*(j+1))) := by
  have h := radialCoverInv_right_frontier_route hW hg hτ hτT hc hL hi hτreal hτright hcap hreal hTail hphys hε hnear j
  simpa only [Int.cast_add,Int.cast_one] using h.1

end IGBlueprint.Lib.N23_1

#print axioms IGBlueprint.Lib.N23_1.rightSpine_segment_eq
#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_right_frontier_route
#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_right_frontier_injective
