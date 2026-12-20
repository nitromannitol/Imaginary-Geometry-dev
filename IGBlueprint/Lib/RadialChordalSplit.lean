import IGBlueprint.Lib.RadialChordalGirs

set_option autoImplicit false
noncomputable section

open Set Filter Finset
open scoped NNReal Real

/-! # The marks of a word on the two sides of a pole

The marks of an ordered word are indexed by `Fin N` with initial gaps `g0` monotone. A pole at
relative angle `y` that avoids every gap splits them:
* the marks below `y` (`lowS`) are the right marks of the chart, in increasing order (`eR`);
* the marks above `y` (`highS`) are the left marks, in decreasing order (`eL`).

Lower sets of the right marks are lower sets of the word, and lower sets of the left marks are
upper sets of the word (`isLowerSet_map_eR`, `isUpperSet_map_eL`). Sums split accordingly
(`sum_split`, `sum_eR`, `sum_eL`). -/

namespace IGBlueprint.Lib.RadialChordalSplit

variable {N : ℕ} (g0 : Fin N → ℝ) (y : ℝ)

/-- The marks below the pole. -/
def lowS : Finset (Fin N) := univ.filter fun i => g0 i < y

/-- The marks above the pole. -/
def highS : Finset (Fin N) := univ.filter fun i => y < g0 i

/-- The right marks, in increasing order. -/
def eR : Fin (lowS g0 y).card ↪o Fin N := (lowS g0 y).orderEmbOfFin rfl

/-- The left marks, in decreasing order. -/
def eL (j : Fin (highS g0 y).card) : Fin N := (highS g0 y).orderEmbOfFin rfl (Fin.rev j)

variable {g0 y}

theorem eR_mem (j : Fin (lowS g0 y).card) : g0 (eR g0 y j) < y := by
  have := (lowS g0 y).orderEmbOfFin_mem rfl j
  exact (mem_filter.1 this).2

theorem eL_mem (j : Fin (highS g0 y).card) : y < g0 (eL g0 y j) := by
  have := (highS g0 y).orderEmbOfFin_mem rfl (Fin.rev j)
  exact (mem_filter.1 this).2

theorem monotone_eR : Monotone (eR g0 y) := (eR g0 y).monotone

theorem antitone_eL : Antitone (eL g0 y) := fun _ _ h =>
  ((highS g0 y).orderEmbOfFin rfl).monotone (Fin.rev_le_rev.2 h)

theorem sum_eR (f : Fin N → ℝ) : ∑ j, f (eR g0 y j) = ∑ i ∈ lowS g0 y, f i := by
  conv_rhs => rw [← map_orderEmbOfFin_univ (lowS g0 y) rfl]
  rw [sum_map]; rfl

theorem sum_eL (f : Fin N → ℝ) : ∑ j, f (eL g0 y j) = ∑ i ∈ highS g0 y, f i := by
  have e : ∑ j, f (eL g0 y j) = ∑ j, f ((highS g0 y).orderEmbOfFin rfl j) :=
    Equiv.sum_comp Fin.revPerm (fun j => f ((highS g0 y).orderEmbOfFin rfl j))
  rw [e]
  conv_rhs => rw [← map_orderEmbOfFin_univ (highS g0 y) rfl]
  rw [sum_map]; rfl

/-- **Sums split** over the two sides of a pole avoiding every gap. -/
theorem sum_split (hav : ∀ i, g0 i ≠ y) (f : Fin N → ℝ) :
    ∑ i, f i = ∑ j, f (eL g0 y j) + ∑ j, f (eR g0 y j) := by
  rw [sum_eL, sum_eR, add_comm, lowS, highS]
  rw [← sum_filter_add_sum_filter_not univ (fun i => g0 i < y)]
  congr 1
  refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
  constructor
  · intro h; exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm (hav i))
  · intro h; exact not_lt.2 h.le

theorem mem_range_eR {a : Fin N} (ha : g0 a < y) :
    ∃ j, eR g0 y j = a := by
  have : a ∈ lowS g0 y := by simpa [lowS] using ha
  rw [← Finset.mem_coe, ← range_orderEmbOfFin (lowS g0 y) rfl] at this
  exact this

theorem mem_range_eL {a : Fin N} (ha : y < g0 a) : ∃ j, eL g0 y j = a := by
  have : a ∈ highS g0 y := by simpa [highS] using ha
  rw [← Finset.mem_coe, ← range_orderEmbOfFin (highS g0 y) rfl] at this
  obtain ⟨j, hj⟩ := this
  exact ⟨Fin.rev j, by simp [eL, hj]⟩

/-- Lower sets of right marks are lower sets of the word. -/
theorem isLowerSet_map_eR (hg : Monotone g0) {S : Finset (Fin (lowS g0 y).card)}
    (hS : IsLowerSet (S : Set (Fin (lowS g0 y).card))) :
    IsLowerSet ((S.map (eR g0 y).toEmbedding : Finset (Fin N)) : Set (Fin N)) := by
  intro b a hab hb
  simp only [coe_map, Set.mem_image, mem_coe, RelEmbedding.coe_toEmbedding] at hb ⊢
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨j', rfl⟩ := mem_range_eR (lt_of_le_of_lt (hg hab) (eR_mem j))
  exact ⟨j', hS ((eR g0 y).le_iff_le.1 hab) hj, rfl⟩

/-- Lower sets of left marks are upper sets of the word. -/
theorem isUpperSet_map_eL (hg : Monotone g0) {S : Finset (Fin (highS g0 y).card)}
    (hS : IsLowerSet (S : Set (Fin (highS g0 y).card))) :
    IsUpperSet ((S.image (eL g0 y) : Finset (Fin N)) : Set (Fin N)) := by
  intro b a hab hb
  simp only [coe_image, Set.mem_image, mem_coe] at hb ⊢
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨j', rfl⟩ := mem_range_eL (lt_of_lt_of_le (eL_mem j) (hg hab))
  refine ⟨j', hS ?_ hj, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 := ((highS g0 y).orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.2 hlt)
  exact absurd hab (not_le.2 h1)

theorem injective_eL : Function.Injective (eL g0 y) := fun a b h =>
  Fin.rev_injective (((highS g0 y).orderEmbOfFin rfl).injective h)

theorem sum_map_eR (f : Fin N → ℝ) (S : Finset (Fin (lowS g0 y).card)) :
    ∑ i ∈ S.map (eR g0 y).toEmbedding, f i = ∑ j ∈ S, f (eR g0 y j) := by
  rw [sum_map]; rfl

theorem sum_image_eL (f : Fin N → ℝ) (S : Finset (Fin (highS g0 y).card)) :
    ∑ i ∈ S.image (eL g0 y), f i = ∑ j ∈ S, f (eL g0 y j) :=
  sum_image fun _ _ _ _ h => injective_eL h

end IGBlueprint.Lib.RadialChordalSplit
