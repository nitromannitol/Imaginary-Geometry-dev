import IGBlueprint.Lib.N53_1FinCUlc

/-!
# Node 53.1: at a later contact the sheets of the past are on one side only

`Str a c`: the band between two walls. `P` is a closed part of the band; at a contact `z` of the two walls all points of `P` on a wall are farther out.
Then `z` is not both in a higher and in a lower sheet of `P` (`not_both`). `hi_down`, `lo_up`: the higher sheets are not below the upper wall, and the
lower sheets are not above the lower wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

variable {f g : ℝ → ℂ} {a c : Passage} {z p : ℂ}

theorem side_dk (hf : ProperLine f) (m : ℤ) (z : ℂ) :
    (deck m z ∈ upSet (deck m ∘ f) ↔ z ∈ upSet f) ∧ (deck m z ∈ downSet (deck m ∘ f) ↔ z ∈ downSet f) := by
  have := side_deck hf 0 m z
  rwa [zero_add, deck_zero_comp] at this

theorem deck_back (z : ℂ) : deck 1 (deck (-1) z) = z := N48_4Fin.deck_neg' 1 z

/-- The order of two contacts of ordered lines. -/
theorem con_le (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) {s s' t t' : ℝ} (e : f s = g t) (e' : f s' = g t') :
    s ≤ s' ↔ t ≤ t' := by
  have hI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  have := contact_le_iff hf hg h (hI s) (hI t) (hI s') (hI t') (by rw [arc_sig, arc_sig, e]) (by rw [arc_sig, arc_sig, e'])
  rwa [Real.sigmoid_le_iff, Real.sigmoid_le_iff] at this

namespace Str'

variable (H : Str a c)
include H

theorem below_aa : Below a.pos (deck 1 ∘ a.pos) := H.h1.trans H.h2

theorem below_cc : Below c.pos (deck 1 ∘ c.pos) := H.h2.trans (N29_9Fin.below_shift H.la H.lc H.h1 1)

/-- The sheets above. -/
theorem hi_down {w : ℂ} (hp : p ∉ downSet a.pos) {j : ℤ} (hj : 1 ≤ j) (e : deck j p = w) : w ∉ downSet (deck 1 ∘ a.pos) := fun h => by
  have h1 := (N48_1Fin.below_all H.la (below_aa H) hj).1 h
  rw [← e] at h1
  exact hp ((side_dk H.la j p).2.1 h1)

/-- The sheets below. -/
theorem lo_up {w : ℂ} (hp : p ∉ upSet c.pos) {j : ℤ} (hj : j ≤ -1) (e : deck j p = w) : w ∉ upSet (deck (-1) ∘ c.pos) := fun h => by
  have h1 := (N48_1Fin.below_all H.lc (below_cc H) hj).2 h
  rw [← e] at h1
  exact hp ((side_dk H.lc j p).1.1 h1)

theorem below_ca : Below (deck (-1) ∘ c.pos) a.pos := by
  have := N29_9Fin.below_shift H.lc (properLine_deck H.la 1) H.h2 (-1)
  rwa [← Function.comp_assoc, show deck (-1) ∘ deck 1 = id by funext z; simp [deck], Function.id_comp] at this

/-- **The higher sheets are not below the upper wall.** -/
theorem hi_c {w : ℂ} (hp : p ∉ downSet a.pos) {j : ℤ} (hj : 1 ≤ j) (e : deck j p = w) : w ∉ downSet c.pos := fun h =>
  hi_down H hp hj e (H.h2.1 h)

/-- **The lower sheets are not above the lower wall.** -/
theorem lo_a {w : ℂ} (hp : p ∉ upSet c.pos) {j : ℤ} (hj : j ≤ -1) (e : deck j p = w) : w ∉ upSet a.pos := fun h =>
  lo_up H hp hj e ((below_ca H).2 h)

/-- The next sheet below at a contact on a higher sheet. -/
theorem sq_a (hz : z ∈ range c.pos) (hp : p ∉ downSet a.pos) {j : ℤ} (hj : 1 ≤ j) (e : deck j p = z) : deck (-1) z ∈ range a.pos := by
  have h1 := hi_down H hp hj e
  refine mem_range_of_notMem H.la (fun h => ?_) fun h => h1 ?_
  · obtain ⟨t, rfl⟩ := hz
    refine H.h2.down H.lc t ?_
    have := (side_dk H.la 1 (deck (-1) (c.pos t))).1.2 h
    rwa [deck_back] at this
  · have := (side_dk H.la 1 (deck (-1) z)).2.2 h
    rwa [deck_back] at this

theorem sq_c (hz : z ∈ range a.pos) (hp : p ∉ upSet c.pos) {j : ℤ} (hj : j ≤ -1) (e : deck j p = z) : deck 1 z ∈ range c.pos := by
  have h1 := lo_up H hp hj e
  have e1 : deck (-1) (deck 1 z) = z := deck_neg 1 z
  refine mem_range_of_notMem H.lc (fun h => h1 ?_) fun h => ?_
  · have := (side_dk H.lc (-1) (deck 1 z)).1.2 h
    rwa [e1] at this
  · obtain ⟨t, rfl⟩ := hz
    refine (below_ca H).up H.la t ?_
    have := (side_dk H.lc (-1) (deck 1 (a.pos t))).2.2 h
    rwa [e1] at this

/-- The contacts of the two walls on two sheets. -/
theorem con_ca {s s' t t' : ℝ} (e : c.pos s = deck 1 (a.pos t)) (e' : c.pos s' = deck 1 (a.pos t')) : s ≤ s' ↔ t ≤ t' :=
  con_le H.lc (properLine_deck H.la 1) H.h2 e e'

/-- Down the higher sheets the positions on the first wall go in one direction. -/
theorem chain_a (n : ℕ) : ∀ {z : ℂ} {x : ℝ}, a.pos x = z → z ∈ range c.pos → p ∉ downSet a.pos → deck ((n:ℤ) + 1) p = z →
    ∃ x₁, a.pos x₁ = deck (-1) z ∧ (x₁ ≤ x → ∃ x' ≤ x, a.pos x' = p) := by
  induction n with
  | zero =>
    intro z x hx hz hp e
    obtain ⟨x₁, h1⟩ := sq_a H hz hp (j := 1) le_rfl (by simpa using e)
    refine ⟨x₁, h1, fun h => ⟨x₁, h, ?_⟩⟩
    rw [h1, ← e]; simpa using deck_neg 1 p
  | succ n ih =>
    intro z x hx hz hp e
    obtain ⟨x₁, h1⟩ := sq_a H hz hp (j := ((n+1:ℕ):ℤ) + 1) (by omega) e
    have e1 : deck ((n:ℤ) + 1) p = deck (-1) z := by
      rw [← e]; simp only [deck]; push_cast; ring
    have h2 : deck (-1) z ∈ range c.pos := by
      refine mem_range_of_notMem H.lc (fun h => ?_) fun h => hi_c H hp (j := (n:ℤ) + 1) (by omega) e1 h
      exact H.h1.down H.la x₁ (h1 ▸ h)
    obtain ⟨x₂, h3, h4⟩ := ih h1 h2 hp e1
    refine ⟨x₁, h1, fun h => ?_⟩
    obtain ⟨y, hy⟩ := hz
    obtain ⟨y₁, hy₁⟩ := h2
    have h5 : y₁ ≤ y := (con_le H.la H.lc H.h1 (h1.trans hy₁.symm) (hx.trans hy.symm)).1 h
    have h6 : x₂ ≤ x₁ := (con_ca H (by rw [hy₁, h3, deck_back]) (by rw [hy, h1, deck_back])).1 h5
    obtain ⟨x', h7, h8⟩ := h4 h6
    exact ⟨x', h7.trans h, h8⟩

theorem chain_c (n : ℕ) : ∀ {z : ℂ} {y : ℝ}, c.pos y = z → z ∈ range a.pos → p ∉ upSet c.pos → deck (-((n:ℤ) + 1)) p = z →
    ∃ y₁, c.pos y₁ = deck 1 z ∧ (y₁ ≤ y → ∃ y' ≤ y, c.pos y' = p) := by
  induction n with
  | zero =>
    intro z y hy hz hp e
    obtain ⟨y₁, h1⟩ := sq_c H hz hp (j := -1) le_rfl (by simpa using e)
    refine ⟨y₁, h1, fun h => ⟨y₁, h, ?_⟩⟩
    rw [h1, ← e]; simpa using deck_back p
  | succ n ih =>
    intro z y hy hz hp e
    obtain ⟨y₁, h1⟩ := sq_c H hz hp (j := -(((n+1:ℕ):ℤ) + 1)) (by omega) e
    have e1 : deck (-((n:ℤ) + 1)) p = deck 1 z := by
      rw [← e]; simp only [deck]; push_cast; ring
    have h2 : deck 1 z ∈ range a.pos := by
      refine mem_range_of_notMem H.la (fun h => lo_a H hp (j := -((n:ℤ) + 1)) (by omega) e1 h) fun h => ?_
      exact H.h1.up H.lc y₁ (h1 ▸ h)
    obtain ⟨y₂, h3, h4⟩ := ih h1 h2 hp e1
    refine ⟨y₁, h1, fun h => ?_⟩
    obtain ⟨x, hx⟩ := hz
    obtain ⟨x₁, hx₁⟩ := h2
    have h5 : x₁ ≤ x := (con_le H.la H.lc H.h1 (hx₁.trans h1.symm) (hx.trans hy.symm)).2 h
    have h6 : y₂ ≤ y₁ := (con_ca H (by rw [h3, hx₁]) (by rw [h1, hx])).2 h5
    obtain ⟨y', h7, h8⟩ := h4 h6
    exact ⟨y', h7.trans h, h8⟩

/-- **A later contact is not on a higher and on a lower sheet of the past.** -/
theorem not_both {P : Set ℂ} (hP : ∀ p ∈ P, p ∉ downSet a.pos ∧ p ∉ upSet c.pos) (hz : z ∈ range a.pos ∩ range c.pos)
    (ha : ∀ x x', a.pos x = z → a.pos x' ∈ P → x < x') (hc : ∀ y y', c.pos y = z → c.pos y' ∈ P → y < y')
    {j k : ℤ} (hj : 1 ≤ j) (hk : k ≤ -1) (h1 : z ∈ deck j '' P) (h2 : z ∈ deck k '' P) : False := by
  obtain ⟨p, hp, e⟩ := h1
  obtain ⟨p', hp', e'⟩ := h2
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hz
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n:ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m:ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
  obtain ⟨x₁, h3, h4⟩ := chain_a H n hx ⟨y, hy⟩ (hP p hp).1 e
  obtain ⟨y₁, h5, h6⟩ := chain_c H m hy ⟨x, hx⟩ (hP p' hp').2 e'
  have h7 : x < x₁ := by
    by_contra hn
    obtain ⟨x', h8, h9⟩ := h4 (not_lt.1 hn)
    exact absurd (ha x x' hx (h9 ▸ hp)) (not_lt.2 h8)
  have h8 : y < y₁ := by
    by_contra hn
    obtain ⟨y', h8, h9⟩ := h6 (not_lt.1 hn)
    exact absurd (hc y y' hy (h9 ▸ hp')) (not_lt.2 h8)
  have h9 := (con_ca H (s := y₁) (s' := y) (t := x) (t' := x₁) (by rw [h5, hx]) (by rw [hy, h3, deck_back])).2 h7.le
  exact absurd h8 (not_lt.2 h9)

end Str'

end IGBlueprint.Lib.N53_1Fin
