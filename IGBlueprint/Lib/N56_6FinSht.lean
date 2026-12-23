import IGBlueprint.Lib.N54_2FinOne
import IGBlueprint.Lib.N56_2FinWal

/-!
# Node 56.6: the sheets of the lifted ray at a point

`L` is the lifted line of the ray, `Good e` its properties. The visits of the point `exp u` are the times `t` with `L t = deck n u`; the number `n`
is the sheet. `between`: the sheets of a point are consecutive. `mono`: the times are monotone in the sheet, in one of the two directions.
`Sd`: one sheet is traced before the cut `s`, the later sheets are on the side `S` of it. `exists_sd`: at a contact which is visited before and
after the cut, the last old sheet has this property.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine SidePair)
open IGBlueprint.Lib.N29_5Fin (Below below_deck exp_deck exp_eq_deck deck_ne range_notMem_sides mem_range_of_notMem)
open IGBlueprint.Lib.N54_2Fin (deck_two deck_inj contact_real middle_real)

/-- The properties of the ray which are used. -/
structure Good (e : PlaneRay) : Prop where
  nice : Nice e
  fine : Fine e
  below : Below e.tipLog (deck 1 ∘ e.tipLog)

variable {e : PlaneRay} {u v : ℂ} {s t : ℝ}

theorem deck_z (z : ℂ) : deck 0 z = z := by simp [deck]

theorem deck_nn (n : ℤ) (z : ℂ) : deck (-n) (deck n z) = z := by rw [deck_two, add_neg_cancel, deck_z]

theorem deck_n (n : ℤ) (z : ℂ) : deck n (deck (-n) z) = z := by rw [deck_two, neg_add_cancel, deck_z]

theorem deck_flip {n : ℤ} {z w : ℂ} : z = deck n w ↔ deck (-n) z = w :=
  ⟨fun h => by rw [h, deck_nn], fun h => by rw [← h, deck_n]⟩

namespace Good
variable (G : Good e)
include G

theorem line : ProperLine e.tipLog := G.fine.line

theorem dline (n : ℤ) : ProperLine (deck n ∘ e.tipLog) := N29_2.properLine_deck G.line n

/-- The sheets are ordered. -/
theorem ord {m n : ℤ} (h : m ≤ n) : Below (deck m ∘ e.tipLog) (deck n ∘ e.tipLog) := below_deck G.line G.below h

/-- **The sheets at a point are consecutive.** -/
theorem between {m n k : ℤ} (h1 : m ≤ k) (h2 : k ≤ n) (hs : e.tipLog s = deck m u) (ht : e.tipLog t = deck n u) :
    ∃ r, e.tipLog r = deck k u := by
  obtain ⟨r, hr⟩ := middle_real (G.dline (-n)) (G.dline (-k)) (G.dline (-m)) (G.ord (by omega)) (G.ord (by omega)) (s := t) (t := s)
    (by show deck (-n) (e.tipLog t) = deck (-m) (e.tipLog s); rw [hs, ht, deck_nn, deck_nn])
  refine ⟨r, deck_flip.2 (Eq.trans hr ?_)⟩
  show deck (-n) (e.tipLog t) = u
  rw [ht, deck_nn]

/-- Two consecutive steps have the same direction. -/
theorem step {k : ℤ} {s₀ s₁ s₂ : ℝ} (h0 : e.tipLog s₀ = deck k u) (h1 : e.tipLog s₁ = deck (k + 1) u) (h2 : e.tipLog s₂ = deck (k + 2) u) :
    s₀ < s₁ ↔ s₁ < s₂ :=
  (contact_real G.line (G.dline 1) G.below (s := s₁) (s' := s₀) (t := s₂) (t' := s₁)
    (by show _ = deck 1 (e.tipLog s₀); rw [h0, h1, deck_two])
    (by show _ = deck 1 (e.tipLog s₁); rw [h1, h2, deck_two]; congr 1; ring)).symm

omit G in
theorem time_ne {m n : ℤ} (h : m ≠ n) (hs : e.tipLog s = deck m u) (ht : e.tipLog t = deck n u) : s ≠ t := fun he => by
  rw [he, ht] at hs; exact deck_ne h.symm u hs

theorem time_eq {n : ℤ} (hs : e.tipLog s = deck n u) (ht : e.tipLog t = deck n u) : s = t := G.line.inj (hs.trans ht.symm)

/-- **The times are monotone in the sheet.** -/
theorem mono (u : ℂ) : (∀ m n s t, m < n → e.tipLog s = deck m u → e.tipLog t = deck n u → s < t) ∨
    (∀ m n s t, m < n → e.tipLog s = deck m u → e.tipLog t = deck n u → t < s) := by
  have hT : ∀ n : ℤ, ∃ r, (∃ r, e.tipLog r = deck n u) → e.tipLog r = deck n u := fun n => by
    by_cases h : ∃ r, e.tipLog r = deck n u
    · obtain ⟨r, hr⟩ := h; exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using hT
  let Q : ℤ → Prop := fun n => ∃ r, e.tipLog r = deck n u
  have hb : ∀ {m n k : ℤ}, Q m → Q n → m ≤ k → k ≤ n → Q k := fun ⟨_, h1⟩ ⟨_, h2⟩ h3 h4 => G.between h3 h4 h1 h2
  have hstep : ∀ k, Q k → Q (k + 1) → Q (k + 1 + 1) → (T k < T (k + 1) ↔ T (k + 1) < T (k + 1 + 1)) := fun k h0 h1 h2 =>
    G.step (hT _ h0) (hT _ h1) (by rw [hT _ h2]; congr 1; ring)
  have hsame : ∀ m n, m ≤ n → Q m → Q (n + 1) → (T m < T (m + 1) ↔ T n < T (n + 1)) := fun m n hmn hm => by
    induction n, hmn using Int.leInduction with
    | base => exact fun _ => Iff.rfl
    | succ n hn ih =>
      intro hq
      exact (ih (hb hm hq (by omega) (by omega))).trans (hstep n (hb hm hq hn (by omega)) (hb hm hq (by omega) (by omega)) hq)
  have hall : ∀ m n, Q m → Q (m + 1) → Q n → Q (n + 1) → (T m < T (m + 1) ↔ T n < T (n + 1)) := fun m n h1 _ h3 h4 => by
    rcases le_total m n with h | h
    · exact hsame m n h h1 h4
    · exact (hsame n m h h3 (by assumption)).symm
  have hup : (∀ k, Q k → Q (k + 1) → T k < T (k + 1)) → ∀ m n, m < n → Q m → Q n → T m < T n := fun hk m n hmn hm => by
    induction n, (show m + 1 ≤ n from hmn) using Int.leInduction with
    | base => exact fun h => hk m hm h
    | succ n hn ih => exact fun h => (ih (by omega) (hb hm h (by omega) (by omega))).trans (hk n (hb hm h (by omega) (by omega)) h)
  have hdn : (∀ k, Q k → Q (k + 1) → T (k + 1) < T k) → ∀ m n, m < n → Q m → Q n → T n < T m := fun hk m n hmn hm => by
    induction n, (show m + 1 ≤ n from hmn) using Int.leInduction with
    | base => exact fun h => hk m hm h
    | succ n hn ih => exact fun h => (hk n (hb hm h (by omega) (by omega)) h).trans (ih (by omega) (hb hm h (by omega) (by omega)))
  have hTe : ∀ {n r}, e.tipLog r = deck n u → r = T n := fun {n r} h => G.time_eq h (hT n ⟨r, h⟩)
  by_cases hc : ∃ k, Q k ∧ Q (k + 1) ∧ T k < T (k + 1)
  · obtain ⟨k, h1, h2, h3⟩ := hc
    refine .inl fun m n s t hmn hs ht => ?_
    rw [hTe hs, hTe ht]
    exact hup (fun k' h4 h5 => (hall k k' h1 h2 h4 h5).1 h3) m n hmn ⟨s, hs⟩ ⟨t, ht⟩
  · push Not at hc
    refine .inr fun m n s t hmn hs ht => ?_
    rw [hTe hs, hTe ht]
    refine hdn (fun k h4 h5 => lt_of_le_of_ne (hc k h4 h5) fun h => ?_) m n hmn ⟨s, hs⟩ ⟨t, ht⟩
    exact time_ne (by omega) (hT _ h4) (hT _ h5) h.symm

end Good

/-- **The last old sheet.** The point `u` is on the line itself, before the cut `s`; the sheets with `later` are visited after the cut, and their
lines are on the side `S`. -/
structure Sd (e : PlaneRay) (u : ℂ) (s : ℝ) (S B : Set ℂ) (later : ℤ → Prop) (j : ℕ) : Prop where
  side : ∃ S', SidePair e.tipLog S S'
  on : u ∈ range e.tipLog
  old : ¬ later 0
  out : ∀ k t, ¬ later k → deck (-k) (e.tipLog t) ∉ S
  inn : ∀ k t, later k → deck (-k) (e.tipLog t) ∉ range e.tipLog → deck (-k) (e.tipLog t) ∈ S
  new : ∀ k t, later k → e.tipLog t = deck k u → s < t
  pre : ∀ k t, ¬ later k → e.tipLog t = deck k u → t < s
  many : ∀ v ∈ range e.tipLog, ∀ F : Finset ℤ, F.card = j → (∀ k ∈ F, later k ∧ ∃ t, e.tipLog t = deck k v) → v ∈ B
  less : ∀ v ∈ range e.tipLog, v ∈ B → ∃ F : Finset ℤ, F.card = j ∧ ∀ k ∈ F, later k ∧ ∃ t, e.tipLog t = deck k v

/-- Sheets after the sheet zero, in increasing order. -/
theorem sd_up (G : Good e) {j : ℕ} (hj : 1 ≤ j) (hu : u ∈ range e.tipLog) (hn : ∀ k t, 0 < k → e.tipLog t = deck k u → s < t)
    (hp : ∀ k t, ¬ 0 < k → e.tipLog t = deck k u → t < s) :
    Sd e u s (downSet e.tipLog) (range (deck (-j) ∘ e.tipLog)) (fun k => 0 < k) j := by
  have h0 : Below (deck 0 ∘ e.tipLog) e.tipLog ∧ Below e.tipLog (deck 0 ∘ e.tipLog) := by
    have : deck 0 ∘ e.tipLog = e.tipLog := funext fun t => deck_z _
    rw [this]; exact ⟨Below.refl _, Below.refl _⟩
  refine ⟨⟨_, .inr ⟨rfl, rfl⟩⟩, hu, lt_irrefl _, fun k t hk => ?_, fun k t hk h => ?_, hn, hp, fun v hv F hF h => ?_, fun v hv hB => ?_⟩
  · exact (h0.2.trans (G.ord (m := 0) (n := -k) (by omega))).up (G.dline _) t
  · by_contra hc
    exact h (mem_range_of_notMem G.line (((G.ord (m := -k) (n := 0) (by omega)).trans h0.1).down (G.dline _) t) hc)
  · obtain ⟨r, hr⟩ := hv
    obtain ⟨k, hk, hjk⟩ : ∃ k ∈ F, (j:ℤ) ≤ k := by
      by_contra hc
      push Not at hc
      have h1 : F ⊆ Finset.Ioo (0:ℤ) j := fun k hk => Finset.mem_Ioo.2 ⟨(h k hk).1, hc k hk⟩
      have h2 := Finset.card_le_card h1
      rw [Int.card_Ioo, hF] at h2; omega
    obtain ⟨t, ht⟩ := (h k hk).2
    obtain ⟨x, hx⟩ := G.between (m := 0) (n := k) (k := j) (u := v) (by omega) hjk (hr.trans (deck_z v).symm) ht
    exact ⟨x, by show deck (-j) (e.tipLog x) = v; rw [hx, deck_nn]⟩
  · obtain ⟨r, hr⟩ := hv
    obtain ⟨t, ht⟩ := hB
    have ht : e.tipLog t = deck j v := deck_flip.2 ht
    refine ⟨Finset.Icc 1 j, by rw [Int.card_Icc]; omega, fun k hk => ?_⟩
    have := Finset.mem_Icc.1 hk
    exact ⟨by omega, G.between (m := 0) (n := j) (k := k) (u := v) (by omega) this.2 (hr.trans (deck_z v).symm) ht⟩

/-- Sheets after the sheet zero, in decreasing order. -/
theorem sd_dn (G : Good e) {j : ℕ} (hj : 1 ≤ j) (hu : u ∈ range e.tipLog) (hn : ∀ k t, k < 0 → e.tipLog t = deck k u → s < t)
    (hp : ∀ k t, ¬ k < 0 → e.tipLog t = deck k u → t < s) :
    Sd e u s (upSet e.tipLog) (range (deck j ∘ e.tipLog)) (fun k => k < 0) j := by
  have h0 : Below (deck 0 ∘ e.tipLog) e.tipLog ∧ Below e.tipLog (deck 0 ∘ e.tipLog) := by
    have : deck 0 ∘ e.tipLog = e.tipLog := funext fun t => deck_z _
    rw [this]; exact ⟨Below.refl _, Below.refl _⟩
  refine ⟨⟨_, .inl ⟨rfl, rfl⟩⟩, hu, lt_irrefl _, fun k t hk => ?_, fun k t hk h => ?_, hn, hp, fun v hv F hF h => ?_, fun v hv hB => ?_⟩
  · exact ((G.ord (m := -k) (n := 0) (by omega)).trans h0.1).down (G.dline _) t
  · by_contra hc
    exact h (mem_range_of_notMem G.line hc ((h0.2.trans (G.ord (m := 0) (n := -k) (by omega))).up (G.dline _) t))
  · obtain ⟨r, hr⟩ := hv
    obtain ⟨k, hk, hjk⟩ : ∃ k ∈ F, k ≤ -(j:ℤ) := by
      by_contra hc
      push Not at hc
      have h1 : F ⊆ Finset.Ioo (-(j:ℤ)) 0 := fun k hk => Finset.mem_Ioo.2 ⟨hc k hk, (h k hk).1⟩
      have h2 := Finset.card_le_card h1
      rw [Int.card_Ioo, hF] at h2; omega
    obtain ⟨t, ht⟩ := (h k hk).2
    obtain ⟨x, hx⟩ := G.between (m := k) (n := 0) (k := -j) (u := v) hjk (by omega) ht (hr.trans (deck_z v).symm)
    exact ⟨x, by show deck j (e.tipLog x) = v; rw [hx, deck_n]⟩
  · obtain ⟨r, hr⟩ := hv
    obtain ⟨t, ht⟩ := hB
    have ht : e.tipLog t = deck (-j) v := by rw [deck_flip, neg_neg]; exact ht
    refine ⟨Finset.Icc (-j) (-1), by rw [Int.card_Icc]; omega, fun k hk => ?_⟩
    have := Finset.mem_Icc.1 hk
    exact ⟨by omega, G.between (m := -j) (n := 0) (k := k) (u := v) this.1 (by omega) ht (hr.trans (deck_z v).symm)⟩

end IGBlueprint.Lib.N56_6Fin
