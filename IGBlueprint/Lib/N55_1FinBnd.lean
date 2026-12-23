import IGBlueprint.Lib.N55_1FinDefs

/-!
# Node 55.1: the sheets of a point in the closed band

`exists_sheets`: the sheets of a point in the closed band form a finite interval of integers. `card_iff`: there are at least `j + 1` of them
exactly if the projection is a contact of index `j`. `one_sheet`: a point of the projected walls has a sheet on a wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below side_deck range_notMem_sides mem_range_of_notMem deck_add exp_eq_deck)
open IGBlueprint.Lib.N48_4Fin (Str)

variable {a c : Passage} {f : ℝ → ℂ}

theorem deck0 (u : ℂ) : deck 0 u = u := by simp [deck]

theorem deck0f (f : ℝ → ℂ) : deck 0 ∘ f = f := funext fun _ => deck0 _

theorem deck_deck (i j : ℤ) (u : ℂ) : deck i (deck j u) = deck (j + i) u := by unfold deck; push_cast; ring

theorem side1 (hf : ProperLine f) (n : ℤ) (u : ℂ) :
    (deck (n + 1) u ∈ upSet (deck 1 ∘ f) ↔ deck n u ∈ upSet f) ∧ (deck (n + 1) u ∈ downSet (deck 1 ∘ f) ↔ deck n u ∈ downSet f) := by
  have h := side_deck hf 0 1 (deck n u)
  rwa [zero_add, deck0f, deck_deck] at h

theorem low_down (hf : ProperLine f) (u : ℂ) : ∃ N : ℤ, ∀ n ≤ N, deck n u ∈ downSet f := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound u.re u.re
  obtain ⟨N, hN⟩ := exists_int_lt ((-H - u.im) / fullTurn)
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  refine ⟨N, fun n hn => hf.mem_downSet_of_ray fun t ht => ?_⟩
  rintro ⟨s, hs⟩
  have h1 := congrArg Complex.re hs
  have h2 := congrArg Complex.im hs
  simp [deck] at h1 h2
  have h3 := hH s ⟨h1.ge, h1.le⟩
  rw [abs_lt] at h3
  have h4 : (n : ℝ) < (-H - u.im) / fullTurn := (Int.cast_le.2 hn).trans_lt hN
  rw [lt_div_iff₀ hT] at h4
  linarith [h3.1, mul_comm (n : ℝ) fullTurn]

theorem high_up (hf : ProperLine f) (u : ℂ) : ∃ N : ℤ, ∀ n ≥ N, deck n u ∈ upSet f := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound u.re u.re
  obtain ⟨N, hN⟩ := exists_int_gt ((H - u.im) / fullTurn)
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  refine ⟨N, fun n hn => hf.mem_upSet_of_ray fun t ht => ?_⟩
  rintro ⟨s, hs⟩
  have h1 := congrArg Complex.re hs
  have h2 := congrArg Complex.im hs
  simp [deck] at h1 h2
  have h3 := hH s ⟨h1.ge, h1.le⟩
  rw [abs_lt] at h3
  have h4 : (H - u.im) / fullTurn < (n : ℝ) := hN.trans_le (Int.cast_le.2 hn)
  rw [div_lt_iff₀ hT] at h4
  linarith [h3.2, mul_comm (n : ℝ) fullTurn]

section
variable (S : Str a c) (u : ℂ)
include S

theorem low_mono {n m : ℤ} (h : n ≤ m) (hn : deck n u ∉ downSet a.pos) : deck m u ∉ downSet a.pos := by
  induction m, h using Int.leInduction with
  | base => exact hn
  | succ k _ ih => exact fun h => ih ((side1 S.la k u).2.1 ((S.h1.trans S.h2).1 h))

theorem upp_anti {n m : ℤ} (h : n ≤ m) (hm : deck m u ∉ upSet c.pos) : deck n u ∉ upSet c.pos := by
  induction m, h using Int.leInduction with
  | base => exact hm
  | succ k _ ih =>
    refine ih fun h => hm ?_
    have h1 : upSet (deck 1 ∘ c.pos) ⊆ upSet (deck 1 ∘ a.pos) := fun z hz => by
      have e := fun g (hg : ProperLine g) => (side_deck hg 0 1 (deck (-1) z)).1
      have e1 := e _ S.la; have e2 := e _ S.lc
      rw [zero_add, deck0f, deck_deck, neg_add_cancel, deck0] at e1 e2
      exact e1.2 (S.h1.2 (e2.1 hz))
    exact S.h2.2 (h1 ((side1 S.lc k u).1.2 h))

/-- Two neighbouring sheets. -/
theorem two_sheets {n : ℤ} (h1 : deck n u ∉ downSet a.pos) (h2 : deck (n + 1) u ∉ upSet c.pos) :
    deck n u ∈ range a.pos ∧ deck (n + 1) u ∈ range c.pos :=
  ⟨mem_range_of_notMem S.la (fun h => h2 (S.h2.2 ((side1 S.la n u).1.2 h))) h1,
    mem_range_of_notMem S.lc h2 fun h => h1 ((side1 S.la n u).2.1 (S.h2.1 h))⟩

/-- **The sheets in the band.** -/
theorem exists_sheets : ∃ n₀ n₁ : ℤ, ∀ n, deck n u ∈ Bd a c ↔ n ∈ Finset.Icc n₀ n₁ := by
  obtain ⟨N, hN⟩ := low_down S.la u
  obtain ⟨M, hM⟩ := high_up S.lc u
  obtain ⟨M', hM'⟩ := high_up S.la u
  obtain ⟨N', hN'⟩ := low_down S.lc u
  obtain ⟨n₀, h1, h2⟩ := Int.exists_least_of_bdd (P := fun n => deck n u ∉ downSet a.pos)
    ⟨N, fun z hz => by by_contra h; exact hz (hN z (not_le.1 h).le)⟩
    ⟨M', fun h => Set.disjoint_left.1 S.la.sides.2.2.1 (hM' _ le_rfl) h⟩
  obtain ⟨n₁, h3, h4⟩ := Int.exists_greatest_of_bdd (P := fun n => deck n u ∉ upSet c.pos)
    ⟨M, fun z hz => by by_contra h; exact hz (hM z (not_le.1 h).le)⟩
    ⟨N', fun h => Set.disjoint_left.1 S.lc.sides.2.2.1 h (hN' _ le_rfl)⟩
  refine ⟨n₀, n₁, fun n => ?_⟩
  rw [Finset.mem_Icc]
  exact ⟨fun h => ⟨h2 n h.1, h4 n h.2⟩, fun h => ⟨low_mono S u h.1 h1, upp_anti S u h.2 h3⟩⟩

theorem a_band {n : ℤ} (h : deck n u ∈ range a.pos) : deck n u ∈ Bd a c := by
  obtain ⟨t, h⟩ := h
  rw [← h]
  exact ⟨(range_notMem_sides S.la t).2, fun h' => (range_notMem_sides S.la t).1 (S.h1.2 h')⟩

theorem c_band {n : ℤ} (h : deck n u ∈ range c.pos) : deck n u ∈ Bd a c := by
  obtain ⟨t, h⟩ := h
  rw [← h]
  exact ⟨fun h' => (range_notMem_sides S.lc t).2 (S.h1.1 h'), (range_notMem_sides S.lc t).1⟩

theorem wl_band {v : ℂ} (h : v ∈ Wl a c) : v ∈ Bd a c := by
  have := h.imp (fun h => a_band S v (n := 0) (by rwa [deck0])) (fun h => c_band S v (n := 0) (by rwa [deck0]))
  rw [deck0] at this
  exact this.elim id id

/-- The interior sheet is the only one. -/
theorem inner_sheet {v : ℂ} (hv : v ∉ Wl a c) (hb : v ∈ Bd a c) (n : ℤ) : deck n v ∈ Bd a c ↔ n = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · exact absurd (.inr (by
        have := (two_sheets S v (n := -1) (low_mono S v (by omega) h.1) (by rw [neg_add_cancel, deck0]; exact hb.2)).2
        rwa [neg_add_cancel, deck0] at this)) hv
    · exact h0
    · exact absurd (.inl (by
        have := (two_sheets S v (n := 0) (by rw [deck0]; exact hb.1) (upp_anti S v (by omega) h.2)).1
        rwa [deck0] at this)) hv
  · rintro rfl; rwa [deck0]

variable {F : Finset ℤ} (hF : ∀ n, n ∈ F ↔ deck n u ∈ Bd a c)
include hF

/-- **The number of sheets and the contacts.** -/
theorem card_iff (j : ℕ) (hj : 1 ≤ j) : j + 1 ≤ F.card ↔ Complex.exp u ∈ Complex.exp '' Ct a c j := by
  obtain ⟨n₀, n₁, h⟩ := exists_sheets S u
  have e : F = Finset.Icc n₀ n₁ := by ext n; rw [hF, h]
  constructor
  · intro hc
    rw [e, Int.card_Icc] at hc
    have m0 := (h n₀).2 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    have m1 := (h (n₀ + j)).2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have h1 := (two_sheets S u m0.1 (upp_anti S u (show n₀ + 1 ≤ n₀ + j by omega) m1.2)).1
    have h2 := (two_sheets S u (n := n₀ + j - 1) (low_mono S u (by omega) m0.1) (by rw [sub_add_cancel]; exact m1.2)).2
    rw [sub_add_cancel] at h2
    obtain ⟨t, ht⟩ := h1
    exact ⟨deck (n₀ + j) u, ⟨h2, t, by rw [Function.comp_apply, ht, deck_deck]⟩, N29_5Fin.exp_deck _ _⟩
  · rintro ⟨v, ⟨hv, t, ht⟩, hvu⟩
    obtain ⟨n, rfl⟩ := exp_eq_deck hvu
    have h1 : deck (n - j) u = a.pos t := by
      have := congrArg (deck (-j)) ht
      rw [Function.comp_apply, deck_deck, deck_deck, add_neg_cancel, deck0] at this
      rw [this]; rfl
    have m1 := (h n).1 (c_band S u hv)
    have m0 := (h (n - j)).1 (a_band S u ⟨t, h1.symm⟩)
    rw [Finset.mem_Icc] at m0 m1
    rw [e, Int.card_Icc]
    omega

omit hF in
theorem finset_of (u : ℂ) : ∃ F : Finset ℤ, ∀ n, n ∈ F ↔ deck n u ∈ Bd a c := by
  obtain ⟨n₀, n₁, h⟩ := exists_sheets S u
  exact ⟨_, fun n => (h n).symm⟩

/-- With two sheets, each sheet in the band is on a wall. -/
theorem wall_of_two (h2 : 2 ≤ F.card) {n : ℤ} (hn : n ∈ F) : deck n u ∈ Wl a c := by
  by_contra hw
  have h1 := inner_sheet S hw ((hF n).1 hn)
  have : F ⊆ {n} := fun m hm => by
    have := (h1 (m - n)).1 (by rw [deck_deck, add_sub_cancel]; exact (hF m).1 hm)
    rw [Finset.mem_singleton]; omega
  have := Finset.card_le_card this
  rw [Finset.card_singleton] at this
  omega

end

end IGBlueprint.Lib.N55_1Fin
