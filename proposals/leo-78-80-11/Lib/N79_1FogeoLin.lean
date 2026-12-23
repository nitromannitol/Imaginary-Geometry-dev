import IGBlueprint.Lib.N54_2FinLin
import IGBlueprint.Lib.N79_1RulOrdStr

/-!
# `GeoStep` of 79.1, part 1: two lines and their sheets

`a` is a proper line below its next sheet, `b` a proper line between them. `low t`, `high t`: the parts of the sheets of `a` up to the time 1 and of the
other sheets of `b` up to the time `t` which lie below and above `b`. `one_side`: after the last time at which `b` passes a closing point of the stub
of `a`, a later point of `b` is never touched from both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N54_2Fin

variable {a b f : ℝ → ℂ}

/-- The line `b` lies between `a` and the next sheet of `a`, and shares no arc with the sheets of `a`. -/
structure Mid (a b : ℝ → ℂ) : Prop where
  la : ProperLine a
  lb : ProperLine b
  lo : Below a b
  hi : Below b (deck 1 ∘ a)
  na : ∀ (i : ℤ) {s t : ℝ}, s < t → ¬ b '' Icc s t ⊆ range (deck i ∘ a)
  nb : ∀ (i : ℤ) {s t : ℝ}, s < t → ¬ a '' Icc s t ⊆ range (deck i ∘ b)

theorem deck0 (z : ℂ) : deck 0 z = z := by simp [deck]

namespace Mid

variable (h : Mid a b)
include h

theorem da (j : ℤ) : ProperLine (deck j ∘ a) := N29_2.properLine_deck h.la j
theorem db (j : ℤ) : ProperLine (deck j ∘ b) := N29_2.properLine_deck h.lb j
theorem aa : Below a (deck 1 ∘ a) := h.lo.trans h.hi

omit h in
theorem shift {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hb : Below f g) (n : ℤ) : Below (deck n ∘ f) (deck n ∘ g) := by
  obtain ⟨h1, h2⟩ := hb
  constructor
  · intro z hz
    have a1 := (side_deck hf 0 n (deck (-n) z)).2
    have a2 := (side_deck hg 0 n (deck (-n) z)).2
    have e : deck n (deck (-n) z) = z := by rw [deck_two]; simp [deck]
    rw [e, zero_add, deck_zero_comp] at a1 a2
    exact a2.2 (h1 (a1.1 hz))
  · intro z hz
    have a1 := (side_deck hf 0 n (deck (-n) z)).1
    have a2 := (side_deck hg 0 n (deck (-n) z)).1
    have e : deck n (deck (-n) z) = z := by rw [deck_two]; simp [deck]
    rw [e, zero_add, deck_zero_comp] at a1 a2
    exact a1.2 (h2 (a2.1 hz))

theorem bb : Below b (deck 1 ∘ b) := h.hi.trans (Mid.shift h.la h.lb h.lo 1)

theorem aj {i j : ℤ} (hij : i ≤ j) : Below (deck i ∘ a) (deck j ∘ a) := below_deck h.la h.aa hij
theorem bj {i j : ℤ} (hij : i ≤ j) : Below (deck i ∘ b) (deck j ∘ b) := below_deck h.lb h.bb hij

theorem a_below {j : ℤ} (hj : j ≤ 0) : Below (deck j ∘ a) b := by
  have := h.aj hj; rw [deck_zero_comp] at this; exact this.trans h.lo
theorem a_above {j : ℤ} (hj : 1 ≤ j) : Below b (deck j ∘ a) := h.hi.trans (h.aj hj)
theorem b_below {j : ℤ} (hj : j ≤ 0) : Below (deck j ∘ b) b := by
  have := h.bj hj; rwa [deck_zero_comp] at this
theorem b_above {j : ℤ} (hj : 0 ≤ j) : Below b (deck j ∘ b) := by
  have := h.bj hj; rwa [deck_zero_comp] at this

/-- The sheets of `a` share no arc. -/
theorem naa {i j : ℤ} (hij : i ≠ j) {s t : ℝ} (hst : s < t) : ¬ (deck i ∘ a) '' Icc s t ⊆ range (deck j ∘ a) := by
  intro hs
  have key : ∀ m : ℤ, (∀ w ∈ Icc s t, ∃ u, deck m (b u) = deck i (a w)) → False := fun m hm => by
    refine h.nb (m - i) hst ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu⟩ := hm w hw
    refine ⟨u, deck_inj (i := i) ?_⟩
    rw [Function.comp_apply, deck_two, ← hu]; congr 1; ring
  rcases lt_or_gt_of_ne hij with h1 | h1
  · refine key i fun w hw => ?_
    obtain ⟨u, hu⟩ := hs ⟨w, hw, rfl⟩
    have h2 := (Mid.shift h.lb (h.da 1) h.hi i).trans (show Below (deck i ∘ deck 1 ∘ a) (deck j ∘ a) from by
      have e : deck i ∘ deck 1 ∘ a = deck (i + 1) ∘ a := funext fun x => by
        simp only [Function.comp_apply]; rw [deck_two, add_comm]
      rw [e]; exact h.aj (by omega))
    exact middle_real (h.da i) (h.db i) (h.da j) (Mid.shift h.la h.lb h.lo i) h2 hu.symm
  · refine key j fun w hw => ?_
    obtain ⟨u, hu⟩ := hs ⟨w, hw, rfl⟩
    have h2 := (Mid.shift h.lb (h.da 1) h.hi j).trans (show Below (deck j ∘ deck 1 ∘ a) (deck i ∘ a) from by
      have e : deck j ∘ deck 1 ∘ a = deck (j + 1) ∘ a := funext fun x => by
        simp only [Function.comp_apply]; rw [deck_two, add_comm]
      rw [e]; exact h.aj (by omega))
    obtain ⟨v, hv⟩ := middle_real (h.da j) (h.db j) (h.da i) (Mid.shift h.la h.lb h.lo j) h2 hu
    exact ⟨v, hv.trans hu⟩

end Mid

/-- **Along the sheets at one point the times are monotone.** -/
theorem times_step (hf : ProperLine f) (hb : Below f (deck 1 ∘ f)) {z : ℂ} {τ : ℤ → ℝ} {i j : ℤ}
    (hτ : ∀ k, i ≤ k → k ≤ j → deck k (f (τ k)) = z) {k l : ℤ} (hk : i ≤ k) (hk' : k + 1 ≤ j) (hl : i ≤ l) (hl' : l + 1 ≤ j) :
    τ k < τ l ↔ τ (k + 1) < τ (l + 1) := by
  have key : ∀ m, i ≤ m → m + 1 ≤ j → f (τ m) = (deck 1 ∘ f) (τ (m + 1)) := fun m h1 h2 => by
    have e1 := hτ m h1 (by omega)
    have e2 := hτ (m + 1) (by omega) h2
    refine deck_inj (i := m) ?_
    rw [e1, Function.comp_apply, deck_two, ← e2, add_comm]
  exact contact_real hf (N29_2.properLine_deck hf 1) hb (key k hk hk') (key l hl hl')

theorem times_ne {z : ℂ} {τ : ℤ → ℝ} {i j : ℤ} (hτ : ∀ k, i ≤ k → k ≤ j → deck k (f (τ k)) = z) {k l : ℤ} (hkl : k ≠ l) (hk : i ≤ k)
    (hk' : k ≤ j) (hl : i ≤ l) (hl' : l ≤ j) : τ k ≠ τ l := fun he => by
  have h1 := hτ k hk hk'
  rw [he] at h1
  exact deck_ne hkl _ (h1.trans (hτ l hl hl').symm)

/-- If the times increase once, they always increase. -/
theorem times_incr (hf : ProperLine f) (hb : Below f (deck 1 ∘ f)) {z : ℂ} {τ : ℤ → ℝ} {i j m : ℤ}
    (hτ : ∀ k, i ≤ k → k ≤ j → deck k (f (τ k)) = z) (hm : i ≤ m) (hm' : m + 1 ≤ j) (hlt : τ m < τ (m + 1)) :
    ∀ k l, i ≤ k → k < l → l ≤ j → τ k < τ l := by
  have h1 : ∀ k, i ≤ k → k + 1 ≤ j → τ k < τ (k + 1) := by
    have up : ∀ n : ℕ, m + n + 1 ≤ j → τ (m + n) < τ (m + n + 1) := by
      intro n
      induction n with
      | zero => intro _; simpa using hlt
      | succ n ih =>
        intro h
        push_cast at h ⊢
        have := (times_step hf hb hτ (k := m + n) (l := m + n + 1) (by omega) (by omega) (by omega) (by omega)).1 (ih (by omega))
        rwa [← add_assoc]
    have dn : ∀ n : ℕ, i ≤ m - n → τ (m - n) < τ (m - n + 1) := by
      intro n
      induction n with
      | zero => intro _; simpa using hlt
      | succ n ih =>
        intro h
        push_cast at h ⊢
        have h2 := (times_step hf hb hτ (k := m - (n + 1)) (l := m - (n + 1) + 1) (by omega) (by omega) (by omega) (by omega)).2
        refine h2 ?_
        have := ih (by omega)
        rwa [show m - ((n : ℤ) + 1) + 1 = m - n by ring]
    intro k hk hk'
    rcases le_total m k with h | h
    · obtain ⟨n, rfl⟩ := Int.le.dest h; exact up n hk'
    · have h' : m - ((m - k).toNat : ℤ) = k := by omega
      have := dn (m - k).toNat (by omega)
      rwa [h'] at this
  intro k l hk hkl hl
  induction l, hkl using Int.leInduction with
  | base => exact h1 k hk hl
  | succ l hkl ih => exact (ih (by omega)).trans (h1 l (by omega) hl)

theorem times_decr (hf : ProperLine f) (hb : Below f (deck 1 ∘ f)) {z : ℂ} {τ : ℤ → ℝ} {i j m : ℤ}
    (hτ : ∀ k, i ≤ k → k ≤ j → deck k (f (τ k)) = z) (hm : i ≤ m) (hm' : m + 1 ≤ j) (hlt : τ (m + 1) < τ m) :
    ∀ k l, i ≤ k → k < l → l ≤ j → τ l < τ k := by
  intro k l hk hkl hl
  rcases lt_or_gt_of_ne (times_ne hτ hkl.ne hk (by omega) (by omega) hl) with h | h
  · exfalso
    rcases lt_or_gt_of_ne (times_ne hτ (show k ≠ k + 1 by omega) hk (by omega) (by omega) (by omega)) with h1 | h1
    · exact lt_asymm hlt (times_incr hf hb hτ hk (by omega) h1 m (m + 1) hm (by omega) hm')
    · -- all steps decrease
      have key : ∀ l, k < l → l ≤ j → τ l < τ k := by
        intro l hkl
        induction l, hkl using Int.leInduction with
        | base => intro _; exact h1
        | succ l hkl ih =>
          intro hl
          have h2 := ih (by omega)
          refine lt_of_le_of_lt (le_of_not_gt fun h3 => ?_) h2
          exact lt_asymm h1 (times_incr hf hb hτ (show i ≤ l by omega) hl h3 k (k + 1) hk (by omega) (by omega))
      exact lt_asymm h (key l hkl hl)
  · exact h

/-- **The time in the middle is at most the larger of the two outer times.** -/
theorem times_mid (hf : ProperLine f) (hb : Below f (deck 1 ∘ f)) {z : ℂ} {τ : ℤ → ℝ} {i j : ℤ}
    (hτ : ∀ k, i ≤ k → k ≤ j → deck k (f (τ k)) = z) {M : ℝ} (h1 : τ i ≤ M) (h2 : τ j ≤ M) {k : ℤ} (hk : i ≤ k) (hk' : k ≤ j) : τ k ≤ M := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · exact h1
  rcases eq_or_lt_of_le hk' with rfl | hk2
  · exact h2
  rcases lt_or_gt_of_ne (times_ne hτ (show i ≠ i + 1 by omega) le_rfl (by omega) (by omega) (by omega)) with h | h
  · exact (times_incr hf hb hτ le_rfl (by omega) h k j hk hk2 le_rfl).le.trans h2
  · exact (times_decr hf hb hτ le_rfl (by omega) h i k le_rfl hk1 hk').le.trans h1

/-- Times on all sheets between two sheets through a point. -/
theorem exists_times (hf : ProperLine f) (hb : Below f (deck 1 ∘ f)) {z : ℂ} {i j : ℤ} {s t : ℝ} (hij : i < j) (hs : deck i (f s) = z)
    (ht : deck j (f t) = z) : ∃ τ : ℤ → ℝ, (∀ k, i ≤ k → k ≤ j → deck k (f (τ k)) = z) ∧ τ i = s ∧ τ j = t := by
  have key : ∀ k, ∃ u, i ≤ k → k ≤ j → deck k (f u) = z := fun k => by
    by_cases hk : i ≤ k ∧ k ≤ j
    · obtain ⟨u, hu⟩ := middle_real (N29_2.properLine_deck hf i) (N29_2.properLine_deck hf k) (N29_2.properLine_deck hf j)
        (below_deck hf hb hk.1) (below_deck hf hb hk.2) (s := s) (t := t) (hs.trans ht.symm)
      exact ⟨u, fun _ _ => hu.trans hs⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose τ hτ using key
  have e1 : τ i = s := hf.inj (deck_inj ((hτ i le_rfl hij.le).trans hs.symm))
  have e2 : τ j = t := hf.inj (deck_inj ((hτ j hij.le le_rfl).trans ht.symm))
  exact ⟨τ, hτ, e1, e2⟩

/-- `b` passes at the time `r` a closing point of the stub of `a`. -/
def Closing (a b : ℝ → ℂ) (r : ℝ) : Prop := ∃ s ≤ 1, ∃ s' ≤ 1, a s = b r ∧ deck 1 (a s') = b r

/-- The sheets of the stub and of the past of `b` below `b`. -/
def Low (a b : ℝ → ℂ) (S : Set ℝ) (z : ℂ) : Prop := (∃ j ≤ (0 : ℤ), ∃ s ≤ 1, deck j (a s) = z) ∨ ∃ j ≤ (-1 : ℤ), ∃ s ∈ S, deck j (b s) = z

/-- The sheets of the stub and of the past of `b` above `b`. -/
def High (a b : ℝ → ℂ) (S : Set ℝ) (z : ℂ) : Prop := (∃ j ≥ (1 : ℤ), ∃ s ≤ 1, deck j (a s) = z) ∨ ∃ j ≥ (1 : ℤ), ∃ s ∈ S, deck j (b s) = z

/-- **No point is touched from both sides.** -/
theorem Mid.one_side (h : Mid a b) {S : Set ℝ} {r : ℝ} (hS : ∀ s ∈ S, s < r) (hc : ¬ Closing a b r) : ¬ (Low a b S (b r) ∧ High a b S (b r)) := by
  have closing : ∀ {i j : ℤ} {s t : ℝ}, i ≤ 0 → 1 ≤ j → s ≤ 1 → t ≤ 1 → deck i (a s) = b r → deck j (a t) = b r → False := by
    intro i j s t hi hj hs ht e1 e2
    obtain ⟨τ, hτ, h1, h2⟩ := exists_times h.la h.aa (show i < j by omega) e1 e2
    refine hc ⟨τ 0, times_mid h.la h.aa hτ (h1 ▸ hs) (h2 ▸ ht) hi (by omega), τ 1, times_mid h.la h.aa hτ (h1 ▸ hs) (h2 ▸ ht) (by omega) hj, ?_,
      hτ 1 (by omega) hj⟩
    have := hτ 0 hi (by omega)
    rwa [deck0] at this
  rintro ⟨⟨i, hi, s, hs, e1⟩ | ⟨i, hi, s, hs, e1⟩, ⟨j, hj, t, ht, e2⟩ | ⟨j, hj, t, ht, e2⟩⟩
  · exact closing hi hj hs ht e1 e2
  · -- the stub from below, the past of `b` from above
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_times h.lb h.bb (show (0 : ℤ) < j by omega) (s := r) (by rw [deck0]) e2
    have hd : ρ 1 < ρ 0 := by
      rcases lt_or_gt_of_ne (times_ne hρ (show (1 : ℤ) ≠ 0 by omega) (by omega) hj le_rfl (by omega)) with h' | h'
      · exact h'
      · have := times_incr h.lb h.bb hρ le_rfl (by omega) h' 0 j le_rfl (by omega) le_rfl
        rw [h1, h2] at this; exact absurd (hS t ht) (lt_asymm this)
    obtain ⟨v, hv⟩ := middle_real h.lb (h.da 1) (h.db j) h.hi ((Mid.shift h.la h.lb h.lo 1).trans (h.bj hj)) (s := r) (t := t) e2.symm
    obtain ⟨τ, hτ, h3, h4⟩ := exists_times h.la h.aa (show i < 1 by omega) e1 hv
    have e3 : a (τ 0) = b (ρ 0) := by have := hτ 0 hi (by omega); rw [deck0] at this; rw [this, h1]
    have e4 : a (τ 1) = b (ρ 1) := deck_inj (i := 1) ((hτ 1 (by omega) le_rfl).trans (hρ 1 (by omega) hj).symm)
    have h5 := (contact_real h.la h.lb h.lo e4 e3).2 hd
    have h6 : τ 0 ≤ 1 := by
      rcases eq_or_lt_of_le hi with rfl | hi'
      · rw [h3]; exact hs
      · exact ((times_decr h.la h.aa hτ hi (by omega) h5 i 0 le_rfl hi' (by omega)).le).trans (h3 ▸ hs)
    exact closing hi le_rfl hs (h5.le.trans h6) e1 (hτ 1 (by omega) le_rfl)
  · -- the past of `b` from below, the stub from above
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_times h.lb h.bb (show i < (0 : ℤ) by omega) (t := r) e1 (by rw [deck0])
    have hd : ρ (-1) < ρ (-1 + 1) := by
      rcases lt_or_gt_of_ne (times_ne hρ (show (-1 : ℤ) ≠ -1 + 1 by omega) (by omega) (by omega) (by omega) (by omega)) with h' | h'
      · exact h'
      · have := times_decr h.lb h.bb hρ hi (by omega) h' i 0 le_rfl (by omega) le_rfl
        rw [h1, h2] at this; exact absurd (hS s hs) (lt_asymm this)
    obtain ⟨v, hv⟩ := middle_real (h.db i) h.la h.lb ((h.bj hi).trans (by
      have := Mid.shift h.lb (h.da 1) h.hi (-1)
      have e : deck (-1) ∘ deck 1 ∘ a = a := funext fun x => by simp only [Function.comp_apply]; rw [deck_two]; simp [deck]
      rwa [e] at this)) h.lo (s := s) (t := r) e1
    have hv' : deck 0 (a v) = b r := by rw [deck0, hv]; exact e1
    obtain ⟨τ, hτ, h3, h4⟩ := exists_times h.la h.aa (show (0 : ℤ) < j by omega) hv' e2
    have e3 : b (ρ (-1 + 1)) = (deck 1 ∘ a) (τ 1) := by
      rw [show (-1 : ℤ) + 1 = 0 by ring, h2]; exact (hτ 1 (by omega) hj).symm
    have e4 : b (ρ (-1)) = (deck 1 ∘ a) (τ 0) := by
      refine deck_inj (i := -1) ?_
      rw [hρ (-1) (by omega) (by omega), Function.comp_apply, deck_two, ← hτ 0 le_rfl (by omega)]; norm_num
    have h5 := (contact_real h.lb (h.da 1) h.hi e4 e3).1 hd
    have h6 : τ 1 ≤ 1 := by
      rcases eq_or_lt_of_le hj with rfl | hj'
      · rw [h4]; exact ht
      · exact ((times_incr h.la h.aa hτ le_rfl (by omega) (by simpa using h5) 1 j (by omega) hj' le_rfl).le).trans (h4 ▸ ht)
    exact closing le_rfl hj (h5.le.trans h6) ht (hτ 0 le_rfl (by omega)) e2
  · obtain ⟨ρ, hρ, h1, h2⟩ := exists_times h.lb h.bb (show i < j by omega) e1 e2
    have e : ρ 0 = r := h.lb.inj (by have := hρ 0 (by omega) (by omega); rwa [deck0] at this)
    have h3 : ρ 0 ≤ max s t := times_mid h.lb h.bb hρ (h1 ▸ le_max_left _ _) (h2 ▸ le_max_right _ _) (by omega) (by omega)
    rw [e] at h3
    rcases le_max_iff.1 h3 with h4 | h4
    · exact absurd (hS s hs) (not_lt.2 h4)
    · exact absurd (hS t ht) (not_lt.2 h4)

end IGBlueprint.Lib.N79_1Fogeo
