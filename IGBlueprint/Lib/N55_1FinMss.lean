import IGBlueprint.Lib.N55_1FinMis

/-!
# Node 55.1: the step 5, in the stored section

`sec_lz`: in each section the strip path runs through the lenses along their chords. `miss_rep`: the statement of `miss_reg` in the stored
section. `missStep`: with two sheets in the band, each sheet is at a contact of the walls with the walls of a neighbour sheet.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (crd occ_shf real_mem)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)

variable {K : ℝ} {p : Seed} {g : PlaneField} {a c : Passage}

/-- **The strip path of one section runs through the lenses.** -/
theorem sec_lz (hK : 4 < K) (G : Sec K p g) : ∃ T, (∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled) ∧
    Lz (wa p g) (wc p g) T (crd K p g) (conicalPath K p g) := by
  rcases lt_or_ge K 8 with h | h
  · obtain ⟨T, φ, S, hT, R, hS⟩ := low_path ⟨hK, h⟩ G
    have h0 : conicalPath K p g = N48_4Fin.strip S := by
      have := hS 0
      rw [shift_zero] at this
      rw [this]; exact congrArg N48_4Fin.strip (deck0f S)
    exact ⟨T, hT, h0 ▸ run_lz R fun l hl => (hT l hl).1⟩
  · have hG := G.two.shape.2.2.2.2.2.1 h
    obtain ⟨k, -, -⟩ := hi_lz (high_hi h G.two) (fun l' h' =>
      (N46_3Fin.dom_full hG.2 G.two.lens.1.1).trans (N46_3Fin.dom_full hG.2 h').symm) (by have := G.two.trace h; exact this)
    refine ⟨{occupiedStrip p (sectorWalls p g)}, by rintro _ rfl; exact G.two.lens, ?_⟩
    rw [high_path h]
    exact ⟨k.str, k.inc, k.all, k.one, k.ne, by rintro _ rfl; exact k.ch _ rfl, k.pnt, k.bnd, k.con, by rintro _ rfl; exact k.len _ rfl, k.oth⟩

theorem dk_packed (m : ℤ) (z : ℂ) : dk m (packed z) = packed (deck m z) := N36_2Fin.dk_pk m z

/-- **No lens has a double point at a contact of two sheets**, in the stored section. -/
theorem miss_rep (hp : p.sector K) (hr : period p.q / 2 < p.r) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled →
    ∀ x' : ℝ, x' ≠ 0 → ∀ z ∈ Q1 (wa p x.rep) (wc p x.rep) ∪ Q2 (wa p x.rep) (wc p x.rep),
      l.chart (realPt x') = packed z → (crd K p x.rep l).visits (realPt (-x'⁻¹)) ≤ 1 := by
  filter_upwards [miss_reg hp hr, sec_ae hp] with x a1 G l hl hs x' hx z hz e
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := G.shf m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw, hm] at a1
  have h1 := a1 (dl l m) (occ_shf G.two.shape b1 b2 hl) (scaled_dl.2 hs) x' hx (deck m z) (by
    unfold Q1 Q2
    rw [b1.pos, b2.pos]
    refine hz.imp ?_ ?_
    · rintro ⟨⟨s, e1⟩, t, e2⟩
      have e1 : (wc p x.rep).pos s = z := e1
      have e2 : deck 1 ((wa p x.rep).pos t) = z := e2
      refine ⟨⟨s, congrArg (deck m) e1⟩, t, ?_⟩
      rw [← e2]
      show deck 1 (deck m _) = deck m (deck 1 _)
      rw [deck_deck, deck_deck, add_comm]; rfl
    · rintro ⟨⟨s, e1⟩, t, e2⟩
      have e1 : deck (-1) ((wc p x.rep).pos s) = z := e1
      have e2 : (wa p x.rep).pos t = z := e2
      refine ⟨⟨s, ?_⟩, t, congrArg (deck m) e2⟩
      rw [← e1]
      show deck (-1) (deck m _) = deck m (deck (-1) _)
      rw [deck_deck, deck_deck, add_comm]; rfl) (by
    show dk m (l.chart (realPt x')) = _
    rw [e, dk_packed])
  rwa [N48_6Fin.crd_shf G.two.shape hl m x.rep] at h1

/-- With two sheets in the band, each of them is at a contact of two neighbour sheets. -/
theorem near_sheet (S : N48_4Fin.Str a c) {u : ℂ} {F : Finset ℤ} (hF : ∀ n, n ∈ F ↔ deck n u ∈ Bd a c) (h2 : 2 ≤ F.card) {n : ℤ} (hn : n ∈ F) :
    deck n u ∈ Q1 a c ∪ Q2 a c := by
  obtain ⟨n₀, n₁, h⟩ := exists_sheets S u
  have hmem : ∀ k, k ∈ F ↔ k ∈ Finset.Icc n₀ n₁ := fun k => by rw [hF, h]
  have e : F = Finset.Icc n₀ n₁ := Finset.ext hmem
  rw [e, Int.card_Icc] at h2
  have hn' := Finset.mem_Icc.1 ((hmem n).1 hn)
  have key : ∀ k, k ∈ F → k + 1 ∈ F → deck k u ∈ range a.pos ∧ deck (k + 1) u ∈ range c.pos := fun k h1 h2 =>
    two_sheets S u ((hF k).1 h1).1 ((hF (k+1)).1 h2).2
  by_cases h3 : n < n₁
  · obtain ⟨k1, t, k2⟩ := key n hn ((hmem _).2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
    refine .inr ⟨⟨t, ?_⟩, k1⟩
    show deck (-1) (c.pos t) = _
    rw [k2, deck_deck, add_neg_cancel_right]
  · have h4 : n - 1 + 1 = n := by ring
    obtain ⟨⟨t, k1⟩, k2⟩ := key (n - 1) ((hmem _).2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (by rwa [h4])
    rw [h4] at k2
    refine .inl ⟨k2, t, ?_⟩
    show deck 1 (a.pos t) = _
    rw [k1, deck_deck, h4]

/-- **Step 5.** The law of the projection is not used. -/
theorem miss_ae (hp : p.sector K) (hr : period p.q / 2 < p.r) : ∀ᵐ x ∂wpField p.r, Mis (wa p x.rep) (wc p x.rep) (Pj K p x.rep) := by
  filter_upwards [miss_rep hp hr, sec_ae hp, viewStep K p hp] with x a1 G ⟨V, _⟩ u F hF h2
  obtain ⟨T, hT, L⟩ := sec_lz hp.1 G
  have h1 : ∀ n ∈ F, Vs (conicalPath K p x.rep) (deck n u) ≤ 1 := by
    intro n hn
    by_cases hc : deck n u ∈ range (wa p x.rep).pos ∩ range (wc p x.rep).pos
    · exact (L.con _ hc).le
    obtain ⟨l, hl, x', hx, e⟩ := L.wall_bank (wall_of_two V.str u hF h2 hn) hc
    rw [L.visits_lens hl (real_mem (-x'⁻¹)) (by rw [N53_5Fin.exch_real hx, e]) hc]
    exact a1 l (hT l hl).1 (hT l hl).2 x' hx _ (near_sheet V.str hF h2 hn) e
  show ((conicalPath K p x.rep).map expPacked).visits _ ≤ _
  rw [V.prj u F fun n hn => V.off _ fun h => hn ((hF n).2 h)]
  calc _ ≤ ∑ n ∈ F, (1 : ℕ∞) := Finset.sum_le_sum h1
    _ = F.card := by simp

theorem missStep : MissStep := fun _ _ hp hr _ => miss_ae hp hr

end IGBlueprint.Lib.N55_1Fin
