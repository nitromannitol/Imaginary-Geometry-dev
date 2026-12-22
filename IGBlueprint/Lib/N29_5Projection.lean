import IGBlueprint.Lib.N29_5Defs
import IGBlueprint.Lib.N29_2D

/-! # Node 29.5, piece `projection`: the open gap is a fundamental domain of the exponential. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N29_5

variable {a b c : Passage}

/-- The `j`-th deck copy of the logarithmic line of `a`. -/
def deckLine (a : Passage) (j : ℤ) (t : ℝ) : ℂ := a.pos t + ((2 * Real.pi * j : ℝ) : ℂ) * I

theorem properLine_of_line (h : a.line) : ProperLine a.pos :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem deckLine_zero (a : Passage) : deckLine a 0 = a.pos := by
  funext t
  simp [deckLine]

theorem pos_eq_deckLine_one (hs : StripData a b c) : c.pos = deckLine a 1 := by
  funext t
  rw [hs.2.2.2.1]
  simp [deckLine, deck, fullTurn]

theorem proper_deckLine (h : a.line) (j : ℤ) : ProperLine (deckLine a j) := by
  have hp := properLine_of_line h
  have hre : Complex.re ∘ deckLine a j = Complex.re ∘ a.pos := by
    funext t
    simp [deckLine]
  refine ⟨hp.cont.add continuous_const, fun s t hst => hp.inj (add_right_cancel hst), ?_, ?_⟩
  · rw [hre]; exact hp.lo
  · rw [hre]; exact hp.hi

/-- The middle line is weakly above `a`, and `c` is weakly above the middle line. -/
theorem above_ab (hs : StripData a b c) : Above a.pos b.pos := fun _ hz =>
  (hs.2.2.2.2.1 hz).1

theorem above_bc (hs : StripData a b c) : Above b.pos c.pos :=
  above_of_below (properLine_of_line hs.2.1) (properLine_of_line hs.2.2.1) fun _ hz =>
    (hs.2.2.2.2.1 hz).2

theorem above_ac (hs : StripData a b c) : Above a.pos c.pos :=
  Above.trans (properLine_of_line hs.1) (properLine_of_line hs.2.1) (above_ab hs) (above_bc hs)

/-- What the projection needs: one line, its deck translate, and their order. -/
structure DeckPair (a c : Passage) : Prop where
  line : a.line
  pos : c.pos = deckLine a 1
  above : Above a.pos c.pos

theorem deckPair_of_strip (hs : StripData a b c) : DeckPair a c :=
  ⟨hs.1, pos_eq_deckLine_one hs, above_ac hs⟩

theorem above_deck_succ (hs : DeckPair a c) (j : ℤ) :
    Above (deckLine a j) (deckLine a (j + 1)) := by
  have h := above_translate (2 * Real.pi * j) (hs.above)
  rw [hs.pos] at h
  have e : (fun t => deckLine a 1 t + ((2 * Real.pi * j : ℝ) : ℂ) * I) = deckLine a (j + 1) := by
    funext t
    simp only [deckLine]
    push_cast
    ring
  rw [e] at h
  exact h

theorem above_deck_le (hs : DeckPair a c) {i j : ℤ} (hij : i ≤ j) :
    upSet (deckLine a j) ⊆ upSet (deckLine a i) ∧
      downSet (deckLine a i) ⊆ downSet (deckLine a j) := by
  induction j, hij using Int.le_induction with
  | base => exact ⟨Subset.rfl, Subset.rfl⟩
  | succ n _ ih =>
    have hf := proper_deckLine hs.line n
    have hg := proper_deckLine hs.line (n + 1)
    exact ⟨(Above.up_subset hf hg (above_deck_succ hs n)).trans ih.1,
      ih.2.trans (Above.down_subset hf hg (above_deck_succ hs n))⟩

/-- The `j`-th open gap. -/
def deckGap (a : Passage) (j : ℤ) : Set ℂ := upSet (deckLine a j) ∩ downSet (deckLine a (j + 1))

theorem gapRegion_eq (hs : DeckPair a c) : a.gapRegion c = deckGap a 0 := by
  change upSet a.pos ∩ downSet c.pos = _
  rw [deckGap, zero_add, deckLine_zero, hs.pos]

theorem isOpen_deckGap (h : a.line) (j : ℤ) : IsOpen (deckGap a j) :=
  (proper_deckLine h j).sides.1.inter (proper_deckLine h (j + 1)).sides.2.1

theorem disjoint_up_down {f : ℝ → ℂ} (hf : ProperLine f) : Disjoint (upSet f) (downSet f) :=
  hf.sides.2.2.1

theorem notMem_of_mem_up {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∈ upSet f) :
    z ∉ range f := by
  have h : z ∈ (range f)ᶜ := by
    rw [← hf.sides.2.2.2.1]; exact Or.inl hz
  exact h

theorem notMem_of_mem_down {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∈ downSet f) :
    z ∉ range f := by
  have h : z ∈ (range f)ᶜ := by
    rw [← hf.sides.2.2.2.1]; exact Or.inr hz
  exact h

theorem deckGap_notMem (hs : DeckPair a c) {j : ℤ} {z : ℂ} (hz : z ∈ deckGap a j) (k : ℤ) :
    z ∉ range (deckLine a k) := by
  rcases le_or_gt k j with h | h
  · exact notMem_of_mem_up (proper_deckLine hs.line k) ((above_deck_le hs h).1 hz.1)
  · exact notMem_of_mem_down (proper_deckLine hs.line k)
      ((above_deck_le hs (Int.add_one_le_iff.2 h)).2 hz.2)

theorem deckGap_unique (hs : DeckPair a c) {i j : ℤ} {z : ℂ} (hi : z ∈ deckGap a i)
    (hj : z ∈ deckGap a j) : i = j := by
  have key : ∀ i j : ℤ, i < j → z ∈ deckGap a i → z ∈ deckGap a j → False := by
    intro i j hij hi hj
    exact Set.disjoint_left.1 (disjoint_up_down (proper_deckLine hs.line (i + 1)))
      ((above_deck_le hs (Int.add_one_le_iff.2 hij)).1 hj.1) hi.2
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem downSet_translate (c : ℝ) (f : ℝ → ℂ) :
    downSet (fun t => f t + (c : ℂ) * Complex.I) = vshift c '' downSet f := by
  ext z
  have hyz : ∀ y : ℝ, (y : ℂ) * Complex.I = vshift c (((y - c : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [vshift_apply]
    push_cast
    ring
  have hmem : ∀ y : ℝ, z ∈ connectedComponentIn
      (range (fun t => f t + (c : ℂ) * Complex.I))ᶜ ((y : ℂ) * Complex.I) ↔
      (vshift c).symm z ∈ connectedComponentIn (range f)ᶜ (((y - c : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [compl_range_vshift, hyz, cc_vshift]
    exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, Homeomorph.symm_apply_apply]; exact hw,
      fun h => ⟨_, h, (vshift c).apply_symm_apply z⟩⟩
  have htend : Tendsto (fun y : ℝ => y - c) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have htend' : Tendsto (fun y : ℝ => y + c) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have hz : z ∈ vshift c '' downSet f ↔ (vshift c).symm z ∈ downSet f :=
    ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, Homeomorph.symm_apply_apply]; exact hw,
      fun h => ⟨_, h, (vshift c).apply_symm_apply z⟩⟩
  rw [hz]
  constructor
  · intro h
    have h' := htend'.eventually h
    refine h'.mono fun y hy => ?_
    have := (hmem (y + c)).1 hy
    simpa using this
  · intro h
    have h' := htend.eventually h
    exact h'.mono fun y hy => (hmem y).2 hy

/-- Deck translation carries the gaps to one another. -/
theorem deckGap_shift {j k : ℤ} {z : ℂ} (hz : z ∈ deckGap a j) :
    z + ((2 * Real.pi * k : ℝ) : ℂ) * I ∈ deckGap a (j + k) := by
  have e : ∀ m : ℤ, deckLine a (m + k) =
      fun t => deckLine a m t + ((2 * Real.pi * k : ℝ) : ℂ) * I := by
    intro m
    funext t
    simp only [deckLine]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [e j, upSet_translate]
    exact ⟨z, hz.1, rfl⟩
  · rw [show j + k + 1 = (j + 1) + k by ring, e (j + 1), downSet_translate]
    exact ⟨z, hz.2, rfl⟩

theorem exp_add_deck (z : ℂ) (k : ℤ) :
    exp (z + ((2 * Real.pi * k : ℝ) : ℂ) * I) = exp z := by
  rw [exp_add, show ((2 * Real.pi * k : ℝ) : ℂ) * I = (k : ℂ) * (2 * (Real.pi : ℂ) * I) by
    push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_mapsTo_gap (hs : DeckPair a c) : MapsTo exp (deckGap a 0) a.slitRegion := by
  intro z hz h
  rcases h with h | ⟨w, ⟨t, rfl⟩, hw⟩
  · exact exp_ne_zero z h
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hw.symm
    refine deckGap_notMem hs hz n ⟨t, ?_⟩
    rw [hn]
    simp only [deckLine]
    push_cast
    ring

theorem exp_injOn_gap (hs : DeckPair a c) : InjOn exp (deckGap a 0) := by
  intro z hz w hw h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have e : z = w + ((2 * Real.pi * n : ℝ) : ℂ) * I := by
    rw [hn]
    push_cast
    ring
  have h1 := deckGap_shift (k := n) hw
  rw [← e, zero_add] at h1
  have h0 := deckGap_unique hs hz h1
  rw [e, ← h0]
  simp

theorem exp_surjOn_gap (hs : DeckPair a c) : SurjOn exp (deckGap a 0) a.slitRegion := by
  intro y hy
  have hy0 : y ≠ 0 := fun h => hy (Or.inl h)
  set w := log y with hw
  have hew : exp w = y := exp_log hy0
  have hoff : ∀ k : ℤ, w ∉ range (deckLine a k) := by
    rintro k ⟨t, ht⟩
    refine hy (Or.inr ⟨a.pos t, ⟨t, rfl⟩, ?_⟩)
    rw [← hew, ← ht, deckLine, exp_add_deck]
  have hside : ∀ k : ℤ, ({w} : Set ℂ) ⊆ closure (upSet (deckLine a k)) ∨
      ({w} : Set ℂ) ⊆ closure (downSet (deckLine a k)) := by
    intro k
    have h : w ∈ upSet (deckLine a k) ∪ downSet (deckLine a k) := by
      rw [(proper_deckLine hs.line k).sides.2.2.2.1]; exact hoff k
    rcases h with h | h
    · exact Or.inl (singleton_subset_iff.2 (subset_closure h))
    · exact Or.inr (singleton_subset_iff.2 (subset_closure h))
  have htr : ∀ (i : ℤ) (t : ℝ),
      deckLine a i t = deckLine a 0 t + ((2 * Real.pi * i : ℝ) : ℂ) * I := by
    intro i t
    simp [deckLine]
  obtain ⟨i, hi⟩ := exists_between (F := deckLine a) (fun i => proper_deckLine hs.line i)
    (c := 2 * Real.pi) (by positivity) htr (singleton_nonempty w) hside
  have hmem : w ∈ deckGap a i := by
    have h := hi (mem_singleton w)
    have hu : ∀ k : ℤ, w ∈ upSet (deckLine a k) ∪ downSet (deckLine a k) := fun k => by
      rw [(proper_deckLine hs.line k).sides.2.2.2.1]; exact hoff k
    refine ⟨?_, ?_⟩
    · rcases hu i with h' | h'
      · exact h'
      · exact absurd h.1 (Set.disjoint_left.1 (proper_deckLine hs.line i).disjoint_closure_up h')
    · rcases hu (i + 1) with h' | h'
      · exact absurd h.2
          (Set.disjoint_left.1 (proper_deckLine hs.line (i + 1)).disjoint_closure_down h')
      · exact h'
  refine ⟨w + ((2 * Real.pi * (-i : ℤ) : ℝ) : ℂ) * I, ?_, ?_⟩
  · have h := deckGap_shift (k := -i) hmem
    rwa [add_neg_cancel] at h
  · rw [exp_add_deck, hew]

theorem projection_deck (hs : DeckPair a c) :
    BijOn Complex.exp (a.gapRegion c) a.slitRegion ∧
    ∀ U, IsComp (a.gapRegion c) U → IsComp a.slitRegion (Complex.exp '' U) := by
  rw [gapRegion_eq hs]
  have hmaps := exp_mapsTo_gap hs
  have hinj := exp_injOn_gap hs
  have hsurj := exp_surjOn_gap hs
  refine ⟨⟨hmaps, hinj, hsurj⟩, ?_⟩
  rintro U ⟨z, hz, rfl⟩
  refine ⟨exp z, hmaps hz, ?_⟩
  have hopen := isOpen_deckGap hs.line 0
  set G := deckGap a 0 with hG
  set U := connectedComponentIn G z with hU
  have hUG : U ⊆ G := connectedComponentIn_subset _ _
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hUo : IsOpen U := hopen.connectedComponentIn
  have hRo : IsOpen (G \ U) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    refine mem_of_superset ((hopen.connectedComponentIn (x := x)).mem_nhds
      (mem_connectedComponentIn hx.1)) fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyU => ?_⟩
    apply hx.2
    have h1 := connectedComponentIn_eq (F := G) hy
    have h2 := connectedComponentIn_eq (F := G) hyU
    rw [hU, h2, ← h1]
    exact mem_connectedComponentIn hx.1
  apply Subset.antisymm
  · exact (isPreconnected_connectedComponentIn.image exp
      continuous_exp.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hzU) ((image_mono hUG).trans hmaps.image_subset)
  · have hcov : connectedComponentIn a.slitRegion (exp z) ⊆ exp '' U ∪ exp '' (G \ U) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hsurj (connectedComponentIn_subset _ _ hy)
      by_cases h : x ∈ U
      · exact Or.inl ⟨x, h, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, h⟩, rfl⟩
    have hdis : Disjoint (exp '' U) (exp '' (G \ U)) := by
      rw [Set.disjoint_left]
      rintro y ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
      exact hx'.2 (hinj hx'.1 (hUG hx) he ▸ hx)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpenMap_exp _ hUo) (isOpenMap_exp _ hRo) hdis hcov
      ⟨exp z, mem_connectedComponentIn (hmaps hz), mem_image_of_mem _ hzU⟩

theorem projection (hs : StripData a b c) :
    BijOn Complex.exp (a.gapRegion c) a.slitRegion ∧
    ∀ U, IsComp (a.gapRegion c) U → IsComp a.slitRegion (Complex.exp '' U) :=
  projection_deck (deckPair_of_strip hs)

end IGBlueprint.Lib.N29_5
