import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N29_6FinEnds

/-!
# Piece 8c, part B: contacts of an ordered line with its translates

`L` is a proper line below its translate `deck 1 ∘ L = L + 2πi`. `mono`: contacts come in the same order on both. `next`: if the line is
at two times on translates of one point, then a neighbouring translate passes through the point at a time in between.
-/

set_option autoImplicit false
noncomputable section
open Set IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08C
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- Contacts of ordered lines come in the same order on both. -/
theorem contact_order {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) {s s' t t' : ℝ}
    (h1 : f s = g s') (h2 : f t = g t') : s < t ↔ s' < t' := by
  obtain ⟨a, ha, rfl⟩ := N29_5Fin.exists_lt s
  obtain ⟨a', ha', rfl⟩ := N29_5Fin.exists_lt s'
  obtain ⟨b, hb, rfl⟩ := N29_5Fin.exists_lt t
  obtain ⟨b', hb', rfl⟩ := N29_5Fin.exists_lt t'
  rw [lt_strictMono.lt_iff_lt ha hb, lt_strictMono.lt_iff_lt ha' hb']
  exact contact_lt_iff hf hg h (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self ha') (Ioo_subset_Icc_self hb)
    (Ioo_subset_Icc_self hb') (by rw [lineArc_mid ha, lineArc_mid ha', h1]) (by rw [lineArc_mid hb, lineArc_mid hb', h2])

theorem deck_add (i j : ℤ) (z : ℂ) : deck i (deck j z) = deck (i + j) z := by
  simp only [IGBlueprint.deck]; push_cast; ring

theorem deck_inj {i : ℤ} {z w : ℂ} (h : deck i z = deck i w) : z = w := add_right_cancel h

theorem deck_zero (z : ℂ) : deck 0 z = z := by simp [IGBlueprint.deck]

theorem deck_one_ne (z : ℂ) : z ≠ deck 1 z := fun h => by
  have h1 := congrArg Complex.im h
  simp [IGBlueprint.deck, fullTurn] at h1

variable {L : ℝ → ℂ}

section Line
variable (hL : ProperLine L) (hB : Below L (deck 1 ∘ L))
include hL hB

theorem mono {s u s' u' : ℝ} (h : L s = deck 1 (L u)) (h' : L s' = deck 1 (L u')) : s < s' ↔ u < u' :=
  contact_order hL (N29_2.properLine_deck hL 1) hB h h'

/-- The translates between two translates through a point pass through the point. -/
theorem middle {s t : ℝ} {m i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ m) (h : L s = deck m (L t)) :
    ∃ x, deck i (L x) = L s := by
  have b1 : Below L (deck i ∘ L) := by
    have := below_deck hL hB h0
    rwa [deck_zero_comp] at this
  by_contra! hn
  have hm : L s ∉ range (deck i ∘ L) := by rintro ⟨x, hx⟩; exact hn x hx
  exact hm (mem_range_of_notMem (N29_2.properLine_deck hL i) (b1.down hL s)
    (by rw [h]; exact (below_deck hL hB hi).up (N29_2.properLine_deck hL m) t))

/-- Going down from the later time. -/
theorem down_chain (n : ℕ) : ∀ {v u w : ℝ}, L v = deck (n + 1 : ℕ) (L u) → L v = deck 1 (L w) →
    (w < v → u ≤ w) ∧ (v < w → w ≤ u) := by
  induction n with
  | zero =>
    intro v u w h1 h2
    have : u = w := hL.inj (deck_inj (i := 1) (by rw [← h2, h1]; norm_num))
    exact ⟨fun _ => this.le, fun _ => this.ge⟩
  | succ n ih =>
    intro v u w h1 h2
    have h3 : L w = deck (n + 1 : ℕ) (L u) := deck_inj (i := 1) (by
      rw [← h2, h1, deck_add]; congr 1; push_cast; ring)
    obtain ⟨x, hx⟩ := middle hL hB (i := 1) zero_le_one (by push_cast; linarith [Int.natCast_nonneg n]) h3
    have h4 := ih h3 hx.symm
    exact ⟨fun h => (h4.1 ((mono hL hB hx.symm h2).1 h)).trans ((mono hL hB hx.symm h2).1 h).le,
      fun h => ((mono hL hB h2 hx.symm).1 h).le.trans (h4.2 ((mono hL hB h2 hx.symm).1 h))⟩

/-- The same with the translates in the other direction. -/
theorem up_chain (n : ℕ) : ∀ {v u w : ℝ}, L u = deck (n + 1 : ℕ) (L v) → L w = deck 1 (L v) →
    (w < v → u ≤ w) ∧ (v < w → w ≤ u) := by
  induction n with
  | zero =>
    intro v u w h1 h2
    have : u = w := hL.inj (by rw [h2, h1]; norm_num)
    exact ⟨fun _ => this.le, fun _ => this.ge⟩
  | succ n ih =>
    intro v u w h1 h2
    have h3 : L u = deck (n + 1 : ℕ) (L w) := by rw [h1, h2, deck_add]; congr 1
    obtain ⟨x, hx⟩ := middle hL hB (i := n) (Int.natCast_nonneg n) (by push_cast; linarith) h3
    have h5 : L x = deck 1 (L w) := deck_inj (i := n) (by rw [hx, h3, deck_add]; congr 1)
    have h4 := ih h3 h5
    exact ⟨fun h => (h4.1 ((mono hL hB h5 h2).2 h)).trans ((mono hL hB h5 h2).2 h).le,
      fun h => ((mono hL hB h2 h5).2 h).le.trans (h4.2 ((mono hL hB h2 h5).2 h))⟩

/-- **A neighbour passes in between.** -/
theorem next {u v : ℝ} (huv : u < v) (he : Complex.exp (L u) = Complex.exp (L v)) :
    ∃ w, u ≤ w ∧ w < v ∧ (L v = deck 1 (L w) ∨ L w = deck 1 (L v)) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hn' : L u = deck n (L v) := by rw [hn]; simp only [IGBlueprint.deck, fullTurn]; push_cast; ring
  rcases lt_trichotomy n 0 with h | h | h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = (m + 1 : ℕ) := ⟨(-n - 1).toNat, by omega⟩
    have h1 : L v = deck (m + 1 : ℕ) (L u) := by rw [← hm, hn', deck_add, neg_add_cancel, deck_zero]
    obtain ⟨w, hw⟩ := middle hL hB (i := 1) zero_le_one (by push_cast; linarith [Int.natCast_nonneg m]) h1
    have h2 := down_chain hL hB m h1 hw.symm
    rcases lt_trichotomy w v with h3 | h3 | h3
    · exact ⟨w, h2.1 h3, h3, Or.inl hw.symm⟩
    · exact absurd (h3 ▸ hw.symm) (deck_one_ne _)
    · exact absurd ((h3.le.trans (h2.2 h3)).trans_lt huv) (lt_irrefl _)
  · rw [h, deck_zero] at hn'
    exact absurd (hL.inj hn') huv.ne
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    rw [hm] at hn'
    obtain ⟨w, hw⟩ := middle hL hB (i := m) (Int.natCast_nonneg m) (by push_cast; linarith) hn'
    have h1 : L w = deck 1 (L v) := deck_inj (i := m) (by rw [hw, hn', deck_add]; congr 1)
    have h2 := up_chain hL hB m hn' h1
    rcases lt_trichotomy w v with h3 | h3 | h3
    · exact ⟨w, h2.1 h3, h3, Or.inr h1⟩
    · exact absurd (h3 ▸ h1) (deck_one_ne _)
    · exact absurd ((h3.le.trans (h2.2 h3)).trans_lt huv) (lt_irrefl _)

/-- The two neighbours are not both visited before. -/
theorem not_both {a b v : ℝ} (h1 : L v = deck 1 (L a)) (ha : a < v) (h2 : L b = deck 1 (L v)) (hb : b < v) : False :=
  absurd ((mono hL hB h1 h2).2 ha) (not_lt.2 hb.le)

/-- For a contact pair, the earlier time is the last visit before the later one. -/
theorem last_visit {s u : ℝ} (h : L s = deck 1 (L u)) {r : ℝ} (hr : r < max s u)
    (he : Complex.exp (L r) = Complex.exp (L (max s u))) : r ≤ min s u := by
  obtain ⟨w, h1, h2, h3⟩ := next hL hB hr he
  rcases lt_trichotomy s u with hsu | hsu | hsu
  · rw [max_eq_right hsu.le] at h2 h3
    rw [min_eq_left hsu.le]
    rcases h3 with h3 | h3
    · exact (not_both hL hB h3 h2 h hsu).elim
    · rwa [← hL.inj (h3.trans h.symm)]
  · exact absurd (hsu ▸ h) (deck_one_ne _)
  · rw [max_eq_left hsu.le] at h2 h3
    rw [min_eq_right hsu.le]
    rcases h3 with h3 | h3
    · rwa [← hL.inj (deck_inj (h3.symm.trans h))]
    · exact (not_both hL hB h hsu h3 h2).elim

end Line

end MoT.S08C
