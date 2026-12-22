import IGBlueprint.Lib.N34_4RoomEndsDefs
import IGBlueprint.Lib.N34_4BandLift

/-! # 34.4 `room_ends`: the lower and upper parts of the band from the two cuts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N29_1

/-- A component of an open set is relatively closed in it. -/
private lemma mem_comp_of_mem_closure {G : Set ℂ} (hG : IsOpen G) {u p : ℂ} (hu : u ∈ G)
    (hp : p ∈ closure (connectedComponentIn G u)) (hpG : p ∈ G) : p ∈ connectedComponentIn G u := by
  have ho : IsOpen (connectedComponentIn G p) := hG.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hp _ ho (mem_connectedComponentIn hpG)
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
  exact mem_connectedComponentIn hpG

/-- A point of the closure of the gap which is not in it lies on one of the two lines. -/
private lemma mem_range_of_not_mem {a c : Passage} (ha : a.line) (hc : c.line) {p : ℂ}
    (hp : p ∈ closure (a.gapRegion c)) (hpG : p ∉ a.gapRegion c) :
    p ∈ range a.pos ∨ p ∈ range c.pos := by
  have pa := N29_5.properLine_of_line ha
  have pc := N29_5.properLine_of_line hc
  obtain ⟨hau, had, haj, hac, -⟩ := pa.sides
  obtain ⟨hcu, hcd, hcj, hcc, -⟩ := pc.sides
  have h1 : p ∈ closure (upSet a.pos) := closure_mono inter_subset_left hp
  have h2 : p ∈ closure (downSet c.pos) := closure_mono inter_subset_right hp
  have h3 : p ∉ downSet a.pos := fun h => (haj.closure_left had).le_bot ⟨h1, h⟩
  have h4 : p ∉ upSet c.pos := fun h => (hcj.symm.closure_left hcu).le_bot ⟨h2, h⟩
  by_contra hn
  push Not at hn
  refine hpG ⟨?_, ?_⟩
  · have : p ∈ (range a.pos)ᶜ := hn.1
    rw [← hac] at this
    exact this.resolve_right h3
  · have : p ∈ (range c.pos)ᶜ := hn.2
    rw [← hcc] at this
    exact this.resolve_left h4

private lemma not_mem_gap_a {a c : Passage} (ha : a.line) (s : ℝ) : a.pos s ∉ a.gapRegion c :=
  fun h => N29_5.notMem_of_mem_up (N29_5.properLine_of_line ha) h.1 ⟨s, rfl⟩

private lemma not_mem_gap_c {a c : Passage} (hc : c.line) (s : ℝ) : c.pos s ∉ a.gapRegion c :=
  fun h => N29_5.notMem_of_mem_down (N29_5.properLine_of_line hc) h.2 ⟨s, rfl⟩

private lemma le_of_closure_lo {a c : Passage} {s t : ℝ} {V W : Set ℂ} (h : CutSides a c s t V W)
    {p : ℂ} (hp : p ∈ closure V) : (∀ v, a.pos v = p → v ≤ s) ∧ (∀ v, c.pos v = p → v ≤ t) := by
  have hd : Disjoint (closure V) W := h.disj.closure_left h.open_hi
  constructor
  · intro v hv
    by_contra hlt
    exact hd.le_bot ⟨hp, hv ▸ h.a_hi v (not_le.1 hlt)⟩
  · intro v hv
    by_contra hlt
    exact hd.le_bot ⟨hp, hv ▸ h.b_hi v (not_le.1 hlt)⟩

private lemma le_of_closure_hi {a c : Passage} {s t : ℝ} {V W : Set ℂ} (h : CutSides a c s t V W)
    {p : ℂ} (hp : p ∈ closure W) : (∀ v, a.pos v = p → s ≤ v) ∧ (∀ v, c.pos v = p → t ≤ v) := by
  have hd : Disjoint (closure W) V := h.disj.symm.closure_left h.open_lo
  constructor
  · intro v hv
    by_contra hlt
    exact hd.le_bot ⟨hp, hv ▸ h.a_lo v (not_le.1 hlt)⟩
  · intro v hv
    by_contra hlt
    exact hd.le_bot ⟨hp, hv ▸ h.b_lo v (not_le.1 hlt)⟩

/-- A component of the gap which meets one side of a cut lies in it. -/
private lemma comp_subset_side {G V W C : Set ℂ} (hV : IsOpen V) (hW : IsOpen W)
    (hd : Disjoint V W) (hcov : G ⊆ V ∪ W) (hC : IsPreconnected C) (hCG : C ⊆ G) {u : ℂ}
    (hu : u ∈ C) (huV : u ∈ V) : C ⊆ V :=
  hC.subset_left_of_subset_union hV hW hd (hCG.trans hcov) ⟨u, hu, huV⟩

/-- The lower part is the gap in `V0`, the upper part the gap in `W1`. -/
theorem room_sides (a c : Passage) (ha : a.line) (hc : c.line) (hac : Above a.pos c.pos)
    (D : Set ℂ) (hD : IsComp (a.gapRegion c) D) (c0 c1 : ℂ) (s0 s1 t0 t1 : ℝ)
    (hr : RoomCorners a c D c0 c1 s0 s1 t0 t1) (V0 W0 V1 W1 : Set ℂ)
    (h0 : CutSides a c s0 t0 V0 W0) (h1 : CutSides a c s1 t1 V1 W1)
    (hb : a.gapRegion c ∩ W0 ∩ V1 ⊆ D) : RoomEnds (a.gapRegion c) D c0 c1 := by
  have pa := N29_5.properLine_of_line ha
  have pc := N29_5.properLine_of_line hc
  set G := a.gapRegion c with hGdef
  have hG : IsOpen G := pa.sides.1.inter pc.sides.2.1
  have hDG : D ⊆ G := by
    obtain ⟨y, -, rfl⟩ := hD
    exact connectedComponentIn_subset _ _
  -- the middle of the two arcs is after the first cut and before the second
  obtain ⟨m, hm0, hm1⟩ := exists_between hr.s_lt
  have hmD : a.pos m ∈ closure D := hr.a_mem (mem_image_of_mem _ ⟨hm0, hm1⟩)
  have hDc : IsPreconnected D := by
    obtain ⟨y, -, rfl⟩ := hD
    exact isPreconnected_connectedComponentIn
  have hDW0 : D ⊆ W0 := by
    obtain ⟨w, hwW, hwD⟩ := mem_closure_iff.1 hmD W0 h0.open_hi (h0.a_hi m hm0)
    exact comp_subset_side h0.open_hi h0.open_lo h0.disj.symm (by rw [union_comm]; exact h0.cover)
      hDc hDG hwD hwW
  have hDV1 : D ⊆ V1 := by
    obtain ⟨w, hwV, hwD⟩ := mem_closure_iff.1 hmD V1 h1.open_lo (h1.a_lo m hm1)
    exact comp_subset_side h1.open_lo h1.open_hi h1.disj h1.cover hDc hDG hwD hwV
  -- a set of the closed complement of the gap meeting a component of it
  have hcl : ∀ u ∈ G, ∀ p ∈ closure (connectedComponentIn G u), p ∉ G →
      p ∈ range a.pos ∨ p ∈ range c.pos := fun u _ p hp hpG =>
    mem_range_of_not_mem ha hc (closure_mono (connectedComponentIn_subset _ _) hp) hpG
  have hnone : ∀ u ∈ G, u ∈ V0 → u ∈ W1 → False := by
    intro u hu huV huW
    set C := connectedComponentIn G u with hC
    have hCG : C ⊆ G := connectedComponentIn_subset _ _
    have huC : u ∈ C := mem_connectedComponentIn hu
    have hCV : C ⊆ V0 := comp_subset_side h0.open_lo h0.open_hi h0.disj h0.cover
      isPreconnected_connectedComponentIn hCG huC huV
    have hCW : C ⊆ W1 := comp_subset_side h1.open_hi h1.open_lo h1.disj.symm
      (by rw [union_comm]; exact h1.cover) isPreconnected_connectedComponentIn hCG huC huW
    have hclosed : IsClosed C := by
      refine isClosed_of_closure_subset fun p hp => ?_
      by_cases hpG : p ∈ G
      · exact mem_comp_of_mem_closure hG hu hp hpG
      have h2 := le_of_closure_lo h0 (closure_mono hCV hp)
      have h3 := le_of_closure_hi h1 (closure_mono hCW hp)
      rcases hcl u hu p hp hpG with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact absurd ((h3.1 v hv).trans (h2.1 v hv)) (not_le.2 hr.s_lt)
      · exact absurd ((h3.2 v hv).trans (h2.2 v hv)) (not_le.2 hr.t_lt)
    have huniv : C = univ := IsClopen.eq_univ ⟨hclosed, hG.connectedComponentIn⟩ ⟨u, huC⟩
    exact not_mem_gap_a (c := c) ha 0 (hCG (huniv ▸ mem_univ _))
  refine ⟨hG, G ∩ V0, G ∩ W1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨huG, huD⟩
    by_cases hv : u ∈ V0
    · exact Or.inl ⟨huG, hv⟩
    by_cases hw : u ∈ W1
    · exact Or.inr ⟨huG, hw⟩
    exact absurd (hb ⟨⟨huG, (h0.cover huG).resolve_left hv⟩, (h1.cover huG).resolve_right hw⟩) huD
  · refine disjoint_left.2 fun p hp hq => ?_
    have h2 := le_of_closure_lo h0 (closure_mono inter_subset_right hp)
    have h3 := le_of_closure_hi h1 (closure_mono inter_subset_right hq)
    by_cases hpG : p ∈ G
    · have hpV : p ∈ V0 := (h0.cover hpG).resolve_right fun h =>
        (h0.disj.closure_left h0.open_hi).le_bot ⟨closure_mono inter_subset_right hp, h⟩
      have hpW : p ∈ W1 := (h1.cover hpG).resolve_left fun h =>
        (h1.disj.symm.closure_left h1.open_lo).le_bot ⟨closure_mono inter_subset_right hq, h⟩
      exact hnone p hpG hpV hpW
    rcases mem_range_of_not_mem ha hc (closure_mono inter_subset_left hp) hpG with
      ⟨v, hv⟩ | ⟨v, hv⟩
    · exact absurd ((h3.1 v hv).trans (h2.1 v hv)) (not_le.2 hr.s_lt)
    · exact absurd ((h3.2 v hv).trans (h2.2 v hv)) (not_le.2 hr.t_lt)
  · rintro p ⟨hpD, hp⟩
    have h2 := le_of_closure_lo h0 (closure_mono inter_subset_right hp)
    have h3 := le_of_closure_hi h0 (closure_mono hDW0 hpD)
    by_cases hpG : p ∈ G
    · have hpD' : p ∈ D := by
        obtain ⟨y, hy, rfl⟩ := hD
        exact mem_comp_of_mem_closure hG hy hpD hpG
      exact absurd (hDW0 hpD') fun h =>
        (h0.disj.closure_left h0.open_hi).le_bot ⟨closure_mono inter_subset_right hp, h⟩
    rcases mem_range_of_not_mem ha hc (closure_mono hDG hpD) hpG with ⟨v, hv⟩ | ⟨v, hv⟩
    · have e : v = s0 := le_antisymm (h2.1 v hv) (h3.1 v hv)
      rw [mem_singleton_iff, ← hv, e, hr.a0]
    · have e : v = t0 := le_antisymm (h2.2 v hv) (h3.2 v hv)
      rw [mem_singleton_iff, ← hv, e, hr.b0]
  · rintro p ⟨hpD, hp⟩
    have h2 := le_of_closure_hi h1 (closure_mono inter_subset_right hp)
    have h3 := le_of_closure_lo h1 (closure_mono hDV1 hpD)
    by_cases hpG : p ∈ G
    · have hpD' : p ∈ D := by
        obtain ⟨y, hy, rfl⟩ := hD
        exact mem_comp_of_mem_closure hG hy hpD hpG
      exact absurd (hDV1 hpD') fun h =>
        (h1.disj.symm.closure_left h1.open_lo).le_bot ⟨closure_mono inter_subset_right hp, h⟩
    rcases mem_range_of_not_mem ha hc (closure_mono hDG hpD) hpG with ⟨v, hv⟩ | ⟨v, hv⟩
    · have e : v = s1 := le_antisymm (h3.1 v hv) (h2.1 v hv)
      rw [mem_singleton_iff, ← hv, e, hr.a1]
    · have e : v = t1 := le_antisymm (h3.2 v hv) (h2.2 v hv)
      rw [mem_singleton_iff, ← hv, e, hr.b1]
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, (∀ v ≤ s0, (a.pos v).re ≤ M) ∧ ∀ v ≤ t0, (c.pos v).re ≤ M := by
      have key : ∀ f : ℝ → ℂ, ProperLine f → ∀ s : ℝ, BddAbove ((fun v => (f v).re) '' Iic s) := by
        intro f hf s
        obtain ⟨T, hT⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_le_atBot (0 : ℝ)))
        have h1 : BddAbove ((fun v => (f v).re) '' Icc T s) :=
          (isCompact_Icc.image (continuous_re.comp hf.cont)).bddAbove
        have h2 : BddAbove ((fun v => (f v).re) '' Iic T) :=
          ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact hT v hv⟩
        refine (h2.union h1).mono ?_
        rintro _ ⟨v, hv, rfl⟩
        rcases le_total v T with h | h
        · exact Or.inl (mem_image_of_mem _ h)
        · exact Or.inr (mem_image_of_mem _ ⟨h, hv⟩)
      obtain ⟨M1, h1⟩ := key _ pa s0
      obtain ⟨M2, h2⟩ := key _ pc t0
      exact ⟨max M1 M2, fun v hv => (h1 (mem_image_of_mem _ hv)).trans (le_max_left _ _),
        fun v hv => (h2 (mem_image_of_mem _ hv)).trans (le_max_right _ _)⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨u, ⟨huG, huV⟩, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    set C := connectedComponentIn G u with hC
    have hCG : C ⊆ G := connectedComponentIn_subset _ _
    have huC : u ∈ C := mem_connectedComponentIn huG
    have hCV : C ⊆ V0 := comp_subset_side h0.open_lo h0.open_hi h0.disj h0.cover
      isPreconnected_connectedComponentIn hCG huC huV
    set H : Set ℂ := {w | M < w.re} with hH
    have hHC : H ⊆ C := by
      refine (convex_halfSpace_re_gt M).isPreconnected.subset_left_of_subset_union
        hG.connectedComponentIn isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun p hp => ?_) ⟨u, hlt, huC⟩
      by_cases hpc : p ∈ closure C
      · left
        by_cases hpG : p ∈ G
        · exact mem_comp_of_mem_closure hG huG hpc hpG
        have h2 := le_of_closure_lo h0 (closure_mono hCV hpc)
        have hp' : M < p.re := hp
        rcases hcl u huG p hpc hpG with ⟨v, hv⟩ | ⟨v, hv⟩
        · exact absurd (hv ▸ hM.1 v (h2.1 v hv)) (not_le.2 hp')
        · exact absurd (hv ▸ hM.2 v (h2.2 v hv)) (not_le.2 hp')
      · exact Or.inr hpc
    obtain ⟨v, hv⟩ := (pc.hi.eventually (eventually_gt_atTop M)).exists
    exact not_mem_gap_c (a := a) hc v (hCG (hHC hv))
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, (∀ v, s1 ≤ v → M ≤ (a.pos v).re) ∧
        ∀ v, t1 ≤ v → M ≤ (c.pos v).re := by
      have key : ∀ f : ℝ → ℂ, ProperLine f → ∀ s : ℝ, BddBelow ((fun v => (f v).re) '' Ici s) := by
        intro f hf s
        obtain ⟨T, hT⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_ge_atTop (0 : ℝ)))
        have h1 : BddBelow ((fun v => (f v).re) '' Icc s T) :=
          (isCompact_Icc.image (continuous_re.comp hf.cont)).bddBelow
        have h2 : BddBelow ((fun v => (f v).re) '' Ici T) :=
          ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact hT v hv⟩
        refine (h2.union h1).mono ?_
        rintro _ ⟨v, hv, rfl⟩
        rcases le_total T v with h | h
        · exact Or.inl (mem_image_of_mem _ h)
        · exact Or.inr (mem_image_of_mem _ ⟨hv, h⟩)
      obtain ⟨M1, h1⟩ := key _ pa s1
      obtain ⟨M2, h2⟩ := key _ pc t1
      exact ⟨min M1 M2, fun v hv => (min_le_left _ _).trans (h1 (mem_image_of_mem _ hv)),
        fun v hv => (min_le_right _ _).trans (h2 (mem_image_of_mem _ hv))⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨u, ⟨huG, huW⟩, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    set C := connectedComponentIn G u with hC
    have hCG : C ⊆ G := connectedComponentIn_subset _ _
    have huC : u ∈ C := mem_connectedComponentIn huG
    have hCW : C ⊆ W1 := comp_subset_side h1.open_hi h1.open_lo h1.disj.symm
      (by rw [union_comm]; exact h1.cover) isPreconnected_connectedComponentIn hCG huC huW
    set H : Set ℂ := {w | w.re < M} with hH
    have hHC : H ⊆ C := by
      refine (convex_halfSpace_re_lt M).isPreconnected.subset_left_of_subset_union
        hG.connectedComponentIn isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun p hp => ?_) ⟨u, hlt, huC⟩
      by_cases hpc : p ∈ closure C
      · left
        by_cases hpG : p ∈ G
        · exact mem_comp_of_mem_closure hG huG hpc hpG
        have h2 := le_of_closure_hi h1 (closure_mono hCW hpc)
        have hp' : p.re < M := hp
        rcases hcl u huG p hpc hpG with ⟨v, hv⟩ | ⟨v, hv⟩
        · exact absurd (hv ▸ hM.1 v (h2.1 v hv)) (not_le.2 hp')
        · exact absurd (hv ▸ hM.2 v (h2.2 v hv)) (not_le.2 hp')
      · exact Or.inr hpc
    obtain ⟨v, hv⟩ := (pc.lo.eventually (eventually_lt_atBot M)).exists
    exact not_mem_gap_c (a := a) hc v (hCG (hHC hv))

end IGBlueprint.Lib.N34_4
