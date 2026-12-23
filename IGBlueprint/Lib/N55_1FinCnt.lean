import IGBlueprint.Lib.N55_1FinBnd
import IGBlueprint.Lib.N55_1FinAsm

/-!
# Node 55.1: the levels, from the visits on each sheet

`visits_eq`: a point of the projected walls with at least two sheets in the band is visited once for each sheet. `level_eq`: the levels are
differences of consecutive contact sets, up to a countable set at level two. `countStep`: the step 6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (exp_deck exp_eq_deck)

variable {K ρ : ℝ} {p : Seed} {a c : Passage} {X : Curve}

/-- The part of the plane covered by several sheets. -/
def Co (a c : Passage) (j : ℕ) : Set ℂ := Complex.exp '' Ct a c j

theorem co_sub (S : N48_4Fin.Str a c) {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : Co a c j ⊆ Co a c i := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨F, hF⟩ := finset_of S u
  exact (card_iff S u hF i hi).1 (by have := (card_iff S u hF j (hi.trans h)).2 ⟨u, hu, rfl⟩; omega)

theorem co_wall {j : ℕ} : Co a c j ⊆ Complex.exp '' Wl a c := image_mono fun _ h => .inr h.1

section
variable (V : Vw K a c X)
include V

/-- The visits are counted on the sheets in the band. -/
theorem visits_sum {u : ℂ} {F : Finset ℤ} (hF : ∀ n, n ∈ F ↔ deck n u ∈ Bd a c) :
    (X.map expPacked).visits (pt (Complex.exp u)) = ∑ n ∈ F, Vs X (deck n u) :=
  V.prj u F fun n hn => V.off _ fun h => hn ((hF n).2 h)

variable (M : Mis a c (X.map expPacked))
include M

/-- **Several sheets: one visit on each.** -/
theorem visits_eq {u : ℂ} {F : Finset ℤ} (hF : ∀ n, n ∈ F ↔ deck n u ∈ Bd a c) (h2 : 2 ≤ F.card) :
    (X.map expPacked).visits (pt (Complex.exp u)) = F.card := by
  refine le_antisymm (M u F hF h2) ?_
  rw [visits_sum V hF]
  calc (F.card : ℕ∞) = ∑ n ∈ F, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun n hn => V.on _ (wall_of_two V.str u hF h2 hn)

omit M in
/-- **One sheet.** -/
theorem visits_one {u : ℂ} (hu : u ∈ Bd a c) {F : Finset ℤ} (hF : ∀ n, n ∈ F ↔ deck n u ∈ Bd a c) (h2 : ¬ 2 ≤ F.card) :
    (X.map expPacked).visits (pt (Complex.exp u)) = Vs X u := by
  have h0 : (0 : ℤ) ∈ F := (hF 0).2 (by rwa [deck0])
  have e : F = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun m hm => ?_⟩
    by_contra hne
    exact h2 (Finset.one_lt_card.2 ⟨m, hm, 0, h0, hne⟩)
  rw [visits_sum V hF, e, Finset.sum_singleton, deck0]

/-- **A level.** -/
theorem level_eq {j : ℕ} (hj : 2 ≤ j) : ∃ D : Set ℂ, D.Countable ∧ (3 ≤ j → D = ∅) ∧
    (X.map expPacked).exactLevel (Complex.exp '' Wl a c) j = (Co a c (j - 1) \ Co a c j) ∪ D := by
  have S := V.str
  refine ⟨(X.map expPacked).exactLevel (Complex.exp '' Wl a c) j \ Co a c 1, ?_, ?_, ?_⟩
  · refine (V.cnt.image Complex.exp).mono ?_
    rintro _ ⟨⟨⟨u, hu, rfl⟩, h1⟩, h2⟩
    obtain ⟨F, hF⟩ := finset_of S u
    have h3 : ¬ 2 ≤ F.card := fun h => h2 ((card_iff S u hF 1 le_rfl).1 h)
    have h1 : _ = (j : ℕ∞) := h1
    rw [visits_one V (wl_band S hu) hF h3] at h1
    exact ⟨u, ⟨hu, by rw [h1]; exact_mod_cast hj⟩, rfl⟩
  · intro h3
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨⟨u, hu, rfl⟩, h1⟩, h2⟩
    obtain ⟨F, hF⟩ := finset_of S u
    have h4 : ¬ 2 ≤ F.card := fun h => h2 ((card_iff S u hF 1 le_rfl).1 h)
    have h1 : _ = (j : ℕ∞) := h1
    rw [visits_one V (wl_band S hu) hF h4] at h1
    have h5 := V.two u hu
    rw [h1] at h5
    have : j ≤ 2 := by exact_mod_cast h5
    omega
  · ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h1⟩
      by_cases h2 : Complex.exp u ∈ Co a c 1
      · left
        obtain ⟨F, hF⟩ := finset_of S u
        have h3 := (card_iff S u hF 1 le_rfl).2 h2
        have h1 : _ = (j : ℕ∞) := h1
        rw [visits_eq V M hF h3] at h1
        have h1 : F.card = j := by exact_mod_cast h1
        exact ⟨(card_iff S u hF (j-1) (by omega)).1 (by omega), fun h => by
          have := (card_iff S u hF j (by omega)).2 h; omega⟩
      · exact .inr ⟨⟨⟨u, hu, rfl⟩, h1⟩, h2⟩
    · rintro (⟨h1, h2⟩ | h)
      · obtain ⟨u, hu, rfl⟩ := co_wall h1
        obtain ⟨F, hF⟩ := finset_of S u
        have h3 := (card_iff S u hF (j-1) (by omega)).2 h1
        have h4 : ¬ j + 1 ≤ F.card := fun h => h2 ((card_iff S u hF j (by omega)).1 h)
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rw [visits_eq V M hF (by omega)]
        exact_mod_cast (by omega : F.card = j)
      · exact h.1

end

/-- The dimensions decrease. -/
theorem dim_anti (hK : 4 < K) (hr : crit K < ρ) {j : ℕ} (hj : 2 ≤ j) (hJ : j ≤ bankJ K ρ) :
    0 < bankDimension K ρ j ∧ bankDimension K ρ (j + 1) < bankDimension K ρ j := by
  have h2 := par_pos hK hr
  have h1 : ((j - 1 : ℕ) : ℝ) < K / (2 * (ρ + 2)) := Nat.lt_ceil.1 (show j - 1 < bankJ K ρ by omega)
  rw [lt_div_iff₀ (by linarith), Nat.cast_sub (by omega), Nat.cast_one] at h1
  have h3 : (2:ℝ) ≤ j := by exact_mod_cast hj
  unfold bankDimension
  have e : ∀ t : ℝ, 2 * t * (ρ + 2) - 2 * ρ = 2 * ((t - 1) * (ρ + 2)) + 4 := fun t => by ring
  have h4 : 0 < ((j:ℝ) - 1) * (ρ + 2) := mul_pos (by linarith) h2
  constructor
  · refine div_pos ?_ (by linarith)
    rw [e]; nlinarith
  · refine div_lt_div_of_pos_right ?_ (by linarith)
    rw [e, e]; push_cast; nlinarith

/-- **Step 6.** -/
theorem countStep : CountStep := by
  intro K ρ p a c X hK hr hq hpr V C M J Y A E
  have S := V.str
  have hthr : ∀ j : ℕ, j < J ↔ (j : ℝ) * p.r - period p.q / 2 < 2 * lp p.q := fun j => by rw [hq, hpr]; exact lt_J_iff hK hr j
  have hemp : ∀ j : ℕ, 1 ≤ j → J ≤ j → Co a c j = ∅ := fun j h1 h2 => by
    unfold Co
    rw [C.none j h1 (not_lt.1 fun h => absurd ((hthr j).2 h) (not_lt.2 h2)), image_empty]
  have hdim : ∀ j : ℕ, 1 ≤ j → j < J → dimH (Co a c j) = ENNReal.ofReal (bankDimension K ρ (j + 1)) := fun j h1 h2 => by
    have h3 := par_dim hK ρ (j + 1)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← hq, ← hpr] at h3
    exact (C.dim j h1 ((hthr j).1 h2)).trans (by rw [h3])
  have hJ1 : 1 ≤ J := Nat.ceil_pos.2 (div_pos (by linarith) (by linarith [par_pos hK hr]))
  have hcard : ∀ {u : ℂ} {F : Finset ℤ}, (∀ n, n ∈ F ↔ deck n u ∈ Bd a c) → 2 ≤ F.card → F.card ≤ J := fun {u F} hF h2 => by
    by_contra h
    have h3 := (card_iff S u hF J (by omega)).1 (by omega)
    rw [show Complex.exp '' Ct a c J = ∅ from hemp J hJ1 le_rfl] at h3
    exact h3
  -- the levels
  have hlev : ∀ j : ℕ, 2 ≤ j → j ≤ J → (E j).Nonempty ∧ dimH (E j) = ENNReal.ofReal (bankDimension K ρ j) := by
    intro j h1 h2
    obtain ⟨D, hD, -, hE⟩ := level_eq V M h1
    obtain ⟨d1, d2⟩ := dim_anti hK hr h1 h2
    have h3 : dimH (Co a c (j - 1)) = ENNReal.ofReal (bankDimension K ρ j) := by
      rw [hdim (j - 1) (by omega) (by omega), show j - 1 + 1 = j by omega]
    have h4 : dimH (Co a c j) < ENNReal.ofReal (bankDimension K ρ j) := by
      by_cases h5 : j < J
      · rw [hdim j (by omega) h5]; exact (ENNReal.ofReal_lt_ofReal_iff d1).2 d2
      · rw [hemp j (by omega) (by omega), dimH_empty]; exact ENNReal.ofReal_pos.2 d1
    have h5 : dimH (Co a c (j - 1) \ Co a c j) = ENNReal.ofReal (bankDimension K ρ j) := by
      refine le_antisymm ((dimH_mono sdiff_subset).trans h3.le) ?_
      have h6 : dimH (Co a c (j - 1)) ≤ max (dimH (Co a c (j - 1) \ Co a c j)) (dimH (Co a c j)) := by
        rw [← dimH_union]
        exact dimH_mono fun z hz => by
          by_cases h : z ∈ Co a c j
          · exact .inr h
          · exact .inl ⟨hz, h⟩
      rw [h3] at h6
      rcases le_max_iff.1 h6 with h | h
      · exact h
      · exact absurd h (not_le.2 h4)
    have h6 : dimH (E j) = ENNReal.ofReal (bankDimension K ρ j) := by
      show dimH ((X.map expPacked).exactLevel (Complex.exp '' Wl a c) j) = _
      rw [hE, dimH_union, h5, hD.dimH_zero, max_eq_left zero_le]
    refine ⟨nonempty_iff_ne_empty.2 fun h => ?_, h6⟩
    rw [h, dimH_empty] at h6
    exact (ENNReal.ofReal_pos.2 d1).ne h6
  have hup : ∀ z ∈ A, Y.visits (pt z) ≤ (↑(max J 2) : ℕ∞) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨F, hF⟩ := finset_of S u
    by_cases h : 2 ≤ F.card
    · refine (M u F hF h).trans ?_
      exact_mod_cast (hcard hF h).trans (le_max_left _ _)
    · refine (visits_one V (wl_band S hu) hF h).le.trans ((V.two u hu).trans ?_)
      exact_mod_cast le_max_right J 2
  have hone : J = 1 → ∀ {u : ℂ} {F : Finset ℤ}, (∀ n, n ∈ F ↔ deck n u ∈ Bd a c) → ¬ 2 ≤ F.card := fun h u F hF h2 => by
    have := hcard hF h2; omega
  have hdbl : J = 1 → (E 2).Nonempty := fun h => by
    obtain ⟨u, hu, h2⟩ := V.dbl
    obtain ⟨F, hF⟩ := finset_of S u
    exact ⟨_, ⟨u, hu, rfl⟩, (visits_one V (wl_band S hu) hF (hone h hF)).trans (le_antisymm (V.two u hu) h2)⟩
  refine ⟨⟨hlev, fun h => ⟨hdbl h, ?_⟩, hup⟩, ?_, ?_⟩
  · obtain ⟨D, hD, -, hE⟩ := level_eq V M le_rfl
    show ((X.map expPacked).exactLevel (Complex.exp '' Wl a c) 2).Countable
    rw [hE, show Co a c (2 - 1) = ∅ from hemp 1 le_rfl h.le, empty_sdiff, empty_union]
    exact hD
  -- the maximum
  · have hI : 2 ≤ intrinsicMax K := by unfold intrinsicMax; split_ifs <;> omega
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hx
    | coe z =>
      have hz : z ≠ 0 := fun h => hx (Or.inl (by rw [h]; rfl))
      obtain ⟨u, rfl⟩ : ∃ u, Complex.exp u = z := ⟨_, Complex.exp_log hz⟩
      obtain ⟨F, hF⟩ := finset_of S u
      show Y.visits (pt (Complex.exp u)) ≤ _
      by_cases h : 2 ≤ F.card
      · refine (M u F hF h).trans ?_
        exact_mod_cast (hcard hF h).trans (le_max_left _ _)
      · have h1 : Y.visits (pt (Complex.exp u)) ≤ (intrinsicMax K : ℕ∞) := by
          rw [show Y.visits (pt (Complex.exp u)) = _ from visits_sum V hF]
          rcases Nat.lt_or_ge F.card 1 with h0 | h0
          · rw [Finset.card_eq_zero.1 (show F.card = 0 by omega), Finset.sum_empty]; exact zero_le
          · obtain ⟨n, rfl⟩ := Finset.card_eq_one.1 (show F.card = 1 by omega)
            rw [Finset.sum_singleton]; exact V.all _
        exact h1.trans (by exact_mod_cast le_max_right _ _)
  · have hreg : ∀ u : ℂ, pt (Complex.exp u) ∈ (({pt 0, pole} : Region)ᶜ) := fun u => by
      rintro (h | h)
      · exact Complex.exp_ne_zero _ (OnePoint.coe_injective h)
      · exact OnePoint.coe_ne_infty _ h
    by_cases h : intrinsicMax K ≤ J
    · have h2 : 2 ≤ J := le_trans (by unfold intrinsicMax; split_ifs <;> omega) h
      obtain ⟨_, ⟨u, -, rfl⟩, h1⟩ := (hlev J h2 le_rfl).1
      exact ⟨_, hreg u, by rw [h1]; exact_mod_cast (max_eq_left h).symm⟩
    · have hm : counterMax K ρ = intrinsicMax K := max_eq_right (not_le.1 h).le
      rcases lt_or_ge K 8 with h8 | h8
      · have hi : intrinsicMax K = 2 := by unfold intrinsicMax; exact ite_eq_left h8
        obtain ⟨_, ⟨u, -, rfl⟩, h1⟩ := hdbl (by omega)
        exact ⟨_, hreg u, by rw [h1, hm, hi]⟩
      · have hi : intrinsicMax K = 3 := by unfold intrinsicMax; exact ite_eq_right (not_lt.2 h8)
        obtain ⟨u, hu, h3⟩ := V.tri h8
        have hb : u ∈ Bd a c := by
          by_contra h4; rw [V.off u h4] at h3; exact absurd h3 (by norm_num)
        obtain ⟨F, hF⟩ := finset_of S u
        have h4 : ¬ 2 ≤ F.card := fun h4 => by
          have := wall_of_two S u hF h4 ((hF 0).2 (by rwa [deck0]))
          rw [deck0] at this; exact hu this
        refine ⟨_, hreg u, ?_⟩
        rw [show Y.visits (pt (Complex.exp u)) = _ from visits_one V hb hF h4, hm]
        refine le_antisymm (V.all u) ?_
        rw [hi]; exact h3

end IGBlueprint.Lib.N55_1Fin
