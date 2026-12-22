import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N5_2Y

/-!
# Node 7.3: the connector step

`conn_facts`: crossing the inactive interval up to the next mark keeps the walk, the relation between
the word and the wall, and lowers the number of marks ahead.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

theorem Hgt.congr {k : ℝ} {s : Side} {u : Wall} {f : SphereMap} {b b' : ℝ → ℝ}
    (hb : Hgt k s u f b) (h : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, b' y = b y) : Hgt k s u f b' := by
  obtain ⟨S, hS, h1⟩ := hb
  obtain ⟨S', hS', h2⟩ := h
  refine ⟨S ∪ S', hS.union hS', fun y hy => ?_⟩
  rw [mem_union, not_or] at hy
  rw [h2 y hy.2]
  exact h1 y hy.1

/-- The marks ahead on the side `s`. -/
def ahead (w : Word) (s : Side) : Finset ℝ := (spots w s).filter fun m => 0 < s.sign * m

theorem mem_spots {w : Word} {s : Side} {x : ℝ} : x ∈ spots w s ↔ x ∈ w.sites s := by
  unfold spots Word.sites
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m.2, hm⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, rfl⟩

theorem mem_ahead {w : Word} {s : Side} {x : ℝ} : x ∈ ahead w s ↔ x ∈ w.sites s ∩ s.ray := by
  unfold ahead
  rw [Finset.mem_filter, mem_spots]
  rfl

theorem breaks_valid (w : Word) (k : ℝ) : (⟨w.heights k, w.breaks⟩ : Steps).valid := by
  intro y hy
  refine N7_1H.stepsOf_valid k w y fun h => hy ?_
  change y ∈ w.breaks
  change y ∈ N7_1H.marksF w at h
  unfold N7_1H.marksF at h
  unfold Word.breaks
  rwa [List.map_append, List.toFinset_append]

/-- The next mark ahead. -/
def nextMark (w : Word) (s : Side) : ℝ := s.sign * sInf (abs '' (w.sites s ∩ s.ray))

theorem nextMark_spec {w : Word} {s : Side} (hE : w.sites s ∩ s.ray ≠ ∅) :
    nextMark w s ∈ ahead w s ∧ ∀ m ∈ ahead w s, s.sign * nextMark w s ≤ s.sign * m := by
  have hset : w.sites s ∩ s.ray = (ahead w s : Set ℝ) := by
    ext x
    exact mem_ahead.symm
  have habs : ∀ m ∈ ahead w s, |m| = s.sign * m := by
    intro m hm
    have h1 : 0 < s.sign * m := (Finset.mem_filter.1 hm).2
    rw [← abs_of_pos h1, abs_mul]
    have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [this, one_mul]
  have hfin : (abs '' (w.sites s ∩ s.ray)).Finite := by
    rw [hset]
    exact (Finset.finite_toSet _).image _
  have hne : (abs '' (w.sites s ∩ s.ray)).Nonempty := (nonempty_iff_ne_empty.2 hE).image _
  obtain ⟨m, hm, he⟩ := hne.csInf_mem hfin
  rw [← mem_ahead] at hm
  have h1 : nextMark w s = m := by
    unfold nextMark
    rw [← he, habs m hm, ← mul_assoc, sign_sq, one_mul]
  rw [h1]
  refine ⟨hm, fun m' hm' => ?_⟩
  rw [← habs m hm, ← habs m' hm', he]
  exact csInf_le hfin.bddBelow ⟨m', mem_ahead.1 hm', rfl⟩

variable {k : ℝ} {s : Side} {u : Wall} {f : SphereMap} {w : Word} {P : Curve}

theorem side_of_mark (hw : w.ordered) {m : ℝ} (hm : m ∈ w.breaks) (h : 0 < s.sign * m) :
    m ∈ spots w s := by
  unfold Word.breaks at hm
  rw [Finset.mem_insert] at hm
  rcases hm with rfl | hm
  · simp at h
  rw [List.mem_toFinset, List.map_append, List.mem_append] at hm
  have h2 : ∀ s' : Side, m ∈ (w.atSide s').map Prod.fst → m ∈ spots w s := by
    intro s' hm'
    by_cases e : s' = s
    · subst e
      exact List.mem_toFinset.2 hm'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm'
      have h3 := signs hw s' p hp
      exfalso
      cases s <;> cases s' <;> simp_all [Side.sign] <;> linarith
  rcases hm with hm | hm
  · exact h2 .left hm
  · exact h2 .right hm

/-- **The connector.** -/
theorem conn_facts (hk : ordinary k) (hw : w.ordered) (hT : Trav s f P)
    (hb : Hgt k s u f (w.heights k)) (hn : w.cum s 0 ≤ -2) (hE : w.sites s ∩ s.ray ≠ ∅) :
    0 < s.sign * nextMark w s ∧
      Trav s (f ∘ translate (nextMark w s : ℂ)) (P.join ((linePiece 0 (nextMark w s)).map f)) ∧
      Hgt k s u (f ∘ translate (nextMark w s : ℂ)) ((w.atNewRoot k (nextMark w s)).heights k) ∧
      (w.atNewRoot k (nextMark w s)).ordered ∧
      (ahead (w.atNewRoot k (nextMark w s)) s).card < (ahead w s).card := by
  obtain ⟨h1, h2⟩ := nextMark_spec hE
  set x := nextMark w s with hx
  have hpos : 0 < s.sign * x := (Finset.mem_filter.1 h1).2
  obtain ⟨h3, h4, h5⟩ := trav_translate hpos
  have hbv := breaks_valid w k
  refine ⟨hpos, hT.comp h3 h4, ?_, N5_2.word_ordered _ _ _ _, ?_⟩
  · have h6 : Hgt k s u (f ∘ aff 1 x) fun y => w.heights k (1 * y + x) := by
      refine hb.aff one_pos ?_
      obtain ⟨S, hS, hS'⟩ := hb.low hk hw hn
      refine ⟨S, hS, fun z hz h0 hzx ho => hS' z hz h0 (fun m hm hmz => ?_) ho⟩
      by_contra hn'
      have h7 : m.1 ∈ ahead w s := Finset.mem_filter.2
        ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩), not_le.1 hn'⟩
      linarith [h2 _ h7]
    rw [translate_eq]
    refine h6.congr ⟨insert 0 ((fun y : ℝ => 1 * y + x) ⁻¹' (w.breaks : Set ℝ)),
      (finite_aff one_pos (Finset.finite_toSet _)).insert 0, fun y hy => ?_⟩
    rw [mem_insert_iff, not_or] at hy
    have h8 : y + x ∉ w.breaks := fun h => hy.2 (by
      show 1 * y + x ∈ (w.breaks : Set ℝ)
      rwa [one_mul])
    have h9 := N5_2Fin.heights_value hk.1 hbv x 0 hy.1 h8
    rw [zero_mul, add_zero] at h9
    rw [one_mul]
    exact h9
  · have hsub : (ahead (w.atNewRoot k x) s).image (fun y => y + x) ⊆ (ahead w s).erase x := by
      intro m hm
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hy
      have h8 : y ∈ ((⟨w.heights k, w.breaks⟩ : Steps).word k x 0).sites s := mem_spots.1 h6
      rw [N5_2Fin.mem_sites_word] at h8
      have hy0 : y ≠ 0 := by rintro rfl; simp at h7
      have h9 := (h8.resolve_left hy0).2.2
      have h10 : 0 < s.sign * (y + x) := by rw [mul_add]; linarith
      refine Finset.mem_erase.2 ⟨fun e => hy0 (by linarith), Finset.mem_filter.2
        ⟨side_of_mark hw h9 h10, h10⟩⟩
    have h6 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (add_left_injective x), Finset.card_erase_of_mem h1] at h6
    have h7 := Finset.card_pos.2 ⟨x, h1⟩
    omega

/-- The marks ahead after an active piece. -/
theorem Stop.ahead_lt {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}
    (h : Stop s W t A Z x c) (hw : w.ordered) (hr : w.ready)
    (hn : (pushed w W t).cum s 0 ≤ -2) (hw' : (pushed w W t).ordered) :
    (ahead (pushed w W t) s).card < (ahead w s).card := by
  have hsub : ahead (pushed w W t) s ⊆
      ((ahead w s).filter fun m => s.sign * x < s.sign * m).image (loc s W t) := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    unfold spots at h1
    rw [atSide_pushed, List.map_map, List.mem_toFinset, List.mem_map] at h1
    obtain ⟨m, hm, rfl⟩ := h1
    change 0 < s.sign * loc s W t m.1 at h2
    have h3 : s.sign * x < s.sign * m.1 := by
      by_contra h3
      rw [(h.lnd.iff _).2 (not_lt.1 h3)] at h2
      simp at h2
    exact Finset.mem_image.2 ⟨m.1, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩), h.lnd.pos.trans h3⟩, h3⟩, rfl⟩
  refine lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le) ?_
  refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
  -- some mark ahead was swallowed, since the threshold was reached
  by_contra hno
  push Not at hno
  have h1 : (pushed w W t).cum s 0 = w.cum s 0 := by
    rw [cum_eq hw', cum_eq hw, atSide_pushed, List.map_map]
    congr 1
    refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
    show s.sign * loc s W t m.1 ≤ 0 ↔ _
    have h2 := signs hw s m hm
    constructor
    · intro h3
      by_contra h4
      have h5 := hno m.1 (Finset.mem_filter.2
        ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩), not_le.1 h4⟩)
      have h6 := h.lnd.beyond h.drv h5
      have h7 := h.lnd.img_pos h.drv h5
      rw [← h.drv.loc_self (not_le.1 h4) h6] at h7
      linarith
    · intro h3
      rw [(h.lnd.iff _).2 (h3.trans h.lnd.pos.le), mul_zero]
  have h2 : ¬ (w.cum .left 0 ≤ -2 ∨ w.cum .right 0 ≤ -2) := by
    rw [← N15_1.threshold_iff_cum]
    exact hr.2
  rw [h1] at hn
  cases s
  · exact h2 (Or.inl hn)
  · exact h2 (Or.inr hn)

end IGBlueprint.Lib.N7_3Fin
