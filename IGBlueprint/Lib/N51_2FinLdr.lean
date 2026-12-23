import IGBlueprint.Lib.N51_2FinFam

/-!
# Node 51.2: the leaders of the groups

`RL k i`, `LL k i`: the curve `i` reaches level `k` and its target is the last one on the right, on the left, of its group.  Each group of level
`k + 1` contains a leader of level `k` (`lead`), which gives the count `count_step`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open scoped Classical

variable {ι : Type}

/-- The curves which meet all arcs from `i` to the right. -/
def AR (χ : SphereMap) (x : ι → ℝ) (i : ι) : Set Curve := {q | ∀ j, x i < x j → ¬ Disjoint q.trace (Ar χ x (i, j))}

/-- The curves which meet all arcs from `i` to the left. -/
def AL (χ : SphereMap) (x : ι → ℝ) (i : ι) : Set Curve := {q | ∀ j, x j < x i → ¬ Disjoint q.trace (Ar χ x (i, j))}

/-- The target `i` is the last one on the right in its group. -/
def RL (χ : SphereMap) (F : Set Sph) (x : ι → ℝ) (T : ι → Curve) (k : ℕ) (i : ι) : Prop :=
  reach F (Ar χ x) k (T i) ∧ cut F (Ar χ x) k (T i) ∈ AR χ x i

/-- The target `i` is the last one on the left in its group. -/
def LL (χ : SphereMap) (F : Set Sph) (x : ι → ℝ) (T : ι → Curve) (k : ℕ) (i : ι) : Prop :=
  reach F (Ar χ x) k (T i) ∧ cut F (Ar χ x) k (T i) ∈ AL χ x i

namespace Fam
variable [Fintype ι] {χ : SphereMap} {F : Set Sph} {x : ι → ℝ} {T : ι → Curve} (H : Fam χ F x T)
include H

theorem exists_right {k : ℕ} {i : ι} (h : reach F (Ar χ x) k (T i)) : ∃ m, same χ F x T k i m ∧ x i ≤ x m ∧ RL χ F x T k m := by
  have hne : (Finset.univ.filter fun j => same χ F x T k i j ∧ x i ≤ x j).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, H.refl h, le_rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ x hne
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hm
  have h3 := H.cut_eq h1
  refine ⟨m, h1, h2, h3.1, fun j hj hd => ?_⟩
  have h4 : same χ F x T k m j := ⟨h3.1, hd⟩
  exact absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, H.trans h1 h4, h2.trans hj.le⟩)) (not_le.2 hj)

theorem exists_left {k : ℕ} {i : ι} (h : reach F (Ar χ x) k (T i)) : ∃ m, same χ F x T k i m ∧ x m ≤ x i ∧ LL χ F x T k m := by
  have hne : (Finset.univ.filter fun j => same χ F x T k i j ∧ x j ≤ x i).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, H.refl h, le_rfl⟩⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ x hne
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hm
  have h3 := H.cut_eq h1
  refine ⟨m, h1, h2, h3.1, fun j hj hd => ?_⟩
  have h4 : same χ F x T k m j := ⟨h3.1, hd⟩
  exact absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, H.trans h1 h4, hj.le.trans h2⟩)) (not_le.2 hj)

/-- Each group of level `k + 1` contains a leader of level `k`. -/
theorem lead {k : ℕ} {i : ι} (h : reach F (Ar χ x) (k + 1) (T i)) : ∃ m, same χ F x T (k + 1) i m ∧ (RL χ F x T k m ∨ LL χ F x T k m) := by
  rcases H.step h with h1 | h1
  · obtain ⟨m, h2, h3, h4⟩ := H.exists_right h.1
    refine ⟨m, ?_, Or.inl h4⟩
    rcases h3.eq_or_lt with h5 | h5
    · rw [← H.inj h5]; exact H.refl h
    · exact h1 m h5 h2
  · obtain ⟨m, h2, h3, h4⟩ := H.exists_left h.1
    refine ⟨m, ?_, Or.inr h4⟩
    rcases h3.eq_or_lt with h5 | h5
    · rw [H.inj h5]; exact H.refl h
    · exact h1 m h5 h2

omit H [Fintype ι] in
theorem right_uniq (H : Fam χ F x T) [Finite ι] {k : ℕ} {i j : ι} (hi : RL χ F x T k i) (hj : RL χ F x T k j) (h : same χ F x T k i j) : i = j := by
  rcases lt_trichotomy (x i) (x j) with h1 | h1 | h1
  · exact absurd h.2 (hi.2 j h1)
  · exact H.inj h1
  · exact absurd (H.symm h).2 (hj.2 i h1)

omit H [Fintype ι] in
theorem left_uniq (H : Fam χ F x T) [Finite ι] {k : ℕ} {i j : ι} (hi : LL χ F x T k i) (hj : LL χ F x T k j) (h : same χ F x T k i j) : i = j := by
  rcases lt_trichotomy (x i) (x j) with h1 | h1 | h1
  · exact absurd (H.symm h).2 (hj.2 i h1)
  · exact H.inj h1
  · exact absurd h.2 (hi.2 j h1)

/-- The groups of level `k + 1` are at most the leaders of level `k` which reach level `k + 1`. -/
theorem count_step {k : ℕ} {B : ι → Prop} (hB : ∀ i j, same χ F x T (k + 1) i j → B i → B j) {P : ι → Prop}
    (hP : ∀ i, P i → reach F (Ar χ x) (k + 1) (T i)) (hu : ∀ i j, P i → P j → same χ F x T (k + 1) i j → i = j) :
    (Finset.univ.filter fun i => P i ∧ B i).card ≤
      (Finset.univ.filter fun i => (reach F (Ar χ x) (k + 1) (T i) ∧ RL χ F x T k i) ∧ B i).card +
      (Finset.univ.filter fun i => (reach F (Ar χ x) (k + 1) (T i) ∧ LL χ F x T k i) ∧ B i).card := by
  refine le_trans ?_ (Finset.card_union_le _ _)
  have hf : ∀ i, ∃ m, P i → same χ F x T (k + 1) i m ∧ (RL χ F x T k m ∨ LL χ F x T k m) := fun i => by
    by_cases h : P i
    · obtain ⟨m, hm⟩ := H.lead (hP i h)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose f hf using hf
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨h3, h4⟩ := hf i h1
    have h5 := (H.cut_eq h3).1
    have h6 := hB _ _ h3 h2
    rcases h4 with h4 | h4
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h5, h4⟩, h6⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h5, h4⟩, h6⟩)
  · intro i hi j hj hij
    have hi1 := (Finset.mem_filter.1 hi).2.1
    have hj1 := (Finset.mem_filter.1 hj).2.1
    refine hu i j hi1 hj1 (H.trans (hf i hi1).1 ?_)
    rw [hij]
    exact H.symm (hf j hj1).1

/-- The number of leaders of level `k`. -/
theorem count_le (k : ℕ) : (Finset.univ.filter fun i => RL χ F x T k i).card + (Finset.univ.filter fun i => LL χ F x T k i).card ≤ 2 ^ (k + 1) := by
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter fun i => RL χ F x T 0 i).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
      H.right_uniq (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 ⟨trivial, H.ini i j⟩
    have h2 : (Finset.univ.filter fun i => LL χ F x T 0 i).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
      H.left_uniq (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 ⟨trivial, H.ini i j⟩
    simpa using Nat.add_le_add h1 h2
  | succ k ih =>
    have h1 := H.count_step (k := k) (B := fun _ => True) (fun _ _ _ _ => trivial) (P := RL χ F x T (k + 1)) (fun i h => h.1)
      (fun i j hi hj h => H.right_uniq hi hj h)
    have h2 := H.count_step (k := k) (B := fun _ => True) (fun _ _ _ _ => trivial) (P := LL χ F x T (k + 1)) (fun i h => h.1)
      (fun i j hi hj h => H.left_uniq hi hj h)
    simp only [and_true] at h1 h2
    have h3 : (Finset.univ.filter fun i => reach F (Ar χ x) (k + 1) (T i) ∧ RL χ F x T k i).card ≤ (Finset.univ.filter fun i => RL χ F x T k i).card :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun i _ h => h.2)
    have h4 : (Finset.univ.filter fun i => reach F (Ar χ x) (k + 1) (T i) ∧ LL χ F x T k i).card ≤ (Finset.univ.filter fun i => LL χ F x T k i).card :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun i _ h => h.2)
    have h5 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

end Fam

end IGBlueprint.Lib.N51_2Fin
