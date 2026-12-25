import MoT.Anc5Def

/-!
# 5.M5, part A: prefix sums of a labelled collection (deterministic)

`pre L r i` is the sum of the lengths `L` of the entries before the entry `i`; for the length of the left bank it is `prefixLen`. `Hit L r i n`: the rational number number `n` lies in the
interval of `i`. `First L r n i`: it is the first one in the list which does. Everything is unchanged under an order isomorphism of the entries which keeps the lengths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M5

variable {X Y : Type}

/-- The occupied entries. -/
abbrev Occ (r : RawChain X) : Type := {n // (r n).isSome}

/-- The object of an occupied entry. -/
def ob (r : RawChain X) (i : Occ r) : X := ((r i).get i.2).2

theorem eq_some (r : RawChain X) (i : Occ r) : r i = some (lab r i, ob r i) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨⟨s, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
  simp only [lab, ob, e, Option.map_some, Option.getD_some, Option.get_some]

theorem lab_get (r : RawChain X) (i : Occ r) : ((r i).get i.2).1 = lab r i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨⟨s, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
  simp only [lab, e, Option.map_some, Option.getD_some, Option.get_some]

/-- The length of an entry, zero if it is empty. -/
def len (L : X → ℝ≥0∞) (r : RawChain X) (i : ℕ) : ℝ≥0∞ := (r i).elim 0 fun q => L q.2

theorem len_occ (L : X → ℝ≥0∞) (r : RawChain X) (i : Occ r) : len L r i = L (ob r i) := by
  unfold len; rw [eq_some r i]; rfl

/-- The sum of the lengths of the entries before the entry `i`. -/
def pre (L : X → ℝ≥0∞) (r : RawChain X) (i : ℕ) : ℝ≥0∞ := ∑' j, if (r j).isSome ∧ lab r j < lab r i then len L r j else 0

/-- The rational number number `n` lies in the interval of the entry `i`. -/
def Hit (L : X → ℝ≥0∞) (r : RawChain X) (i n : ℕ) : Prop :=
  0 < Anc.ratSeq n ∧ ENNReal.ofReal (Anc.ratSeq n) ∈ Ioo (pre L r i) (pre L r i + len L r i)

/-- The rational number number `n` is the first one of the list which lies in the interval of the entry `i`. -/
def First (L : X → ℝ≥0∞) (r : RawChain X) (n i : ℕ) : Prop :=
  (r i).isSome ∧ Hit L r i n ∧ ∀ m < n, ¬ Hit L r i m

theorem pre_occ (L : X → ℝ≥0∞) (r : RawChain X) (i : ℕ) : pre L r i = ∑' j : Occ r, if lab r j < lab r i then L (ob r j) else 0 := by
  have h : Function.support (fun j => if (r j).isSome ∧ lab r j < lab r i then len L r j else 0) ⊆ {j | (r j).isSome} := by
    intro j hj
    by_contra h
    exact hj (ite_eq_right fun h' => h h'.1)
  unfold pre
  rw [← tsum_subtype_eq_of_support_subset h]
  refine tsum_congr fun j => ?_
  rw [← len_occ L r j]
  have := j.2
  simp only [mem_ofPred_eq] at this
  simp only [this, true_and]

/-- An order isomorphism of the entries which keeps the lengths keeps the prefix sums. -/
theorem pre_iso {L : X → ℝ≥0∞} {M : Y → ℝ≥0∞} {r : RawChain X} {s : RawChain Y} (e : Occ r ≃ Occ s)
    (hL : ∀ j, L (ob r j) = M (ob s (e j))) (hlt : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) (i : Occ r) :
    pre L r i = pre M s (e i) := by
  rw [pre_occ, pre_occ, ← e.tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [hL j, hlt j i]

theorem hit_iso {L : X → ℝ≥0∞} {M : Y → ℝ≥0∞} {r : RawChain X} {s : RawChain Y} (e : Occ r ≃ Occ s)
    (hL : ∀ j, L (ob r j) = M (ob s (e j))) (hlt : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) (i : Occ r) (n : ℕ) :
    Hit L r i n ↔ Hit M s (e i) n := by
  unfold Hit
  rw [pre_iso e hL hlt, len_occ, len_occ, hL i]

theorem first_iso {L : X → ℝ≥0∞} {M : Y → ℝ≥0∞} {r : RawChain X} {s : RawChain Y} (e : Occ r ≃ Occ s)
    (hL : ∀ j, L (ob r j) = M (ob s (e j))) (hlt : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) (i : Occ r) (n : ℕ) :
    First L r n i ↔ First M s n (e i) := by
  unfold First
  simp only [hit_iso e hL hlt i, i.2, (e i).2]

/-- The same collection, as an isomorphism of the entries. -/
theorem exists_iso {r s : RawChain X} (h : SameChain r s) : ∃ e : Occ r ≃ Occ s, (∀ j, ob r j = ob s (e j)) ∧
    ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j) := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, h1, fun i j => by simpa only [lab_get] using h2 i j⟩

theorem sameChain_of_iso {r s : RawChain X} (e : Occ r ≃ Occ s) (h1 : ∀ j, ob r j = ob s (e j))
    (h2 : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) : SameChain r s :=
  ⟨e, h1, fun i j => by simpa only [lab_get] using h2 i j⟩

/-- **Good collection**: lengths are positive, prefix sums finite, labels different. -/
structure Tidy (L : X → ℝ≥0∞) (r : RawChain X) : Prop where
  pos : ∀ i : Occ r, 0 < L (ob r i)
  fin : ∀ i : Occ r, pre L r i < ⊤
  inj : ∀ i j : Occ r, lab r i = lab r j → i = j

section
variable {L : X → ℝ≥0∞} {r : RawChain X} (H : Tidy L r)

/-- An entry ends before each later one begins. -/
theorem pre_add_le {i j : Occ r} (h : lab r i < lab r j) : pre L r i + L (ob r i) ≤ pre L r j := by
  have e : L (ob r i) = ∑' k : Occ r, if k = i then L (ob r k) else 0 := (tsum_ite_eq i fun k => L (ob r k)).symm
  rw [pre_occ, pre_occ, e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = i
  · subst hk; simp [h]
  · by_cases hk' : lab r k < lab r i
    · simp [hk, hk', hk'.trans h]
    · simp [hk, hk']

include H

theorem pre_lt_iff (i j : Occ r) : pre L r i < pre L r j ↔ lab r i < lab r j := by
  have key : ∀ i j : Occ r, lab r i < lab r j → pre L r i < pre L r j := fun i j h =>
    (ENNReal.lt_add_right (H.fin i).ne (H.pos i).ne').trans_le (pre_add_le h)
  refine ⟨fun h => ?_, key i j⟩
  rcases lt_trichotomy (lab r i) (lab r j) with h1 | h1 | h1
  · exact h1
  · rw [H.inj i j h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (key j i h1) h.not_gt

/-- No rational number lies in two intervals. -/
theorem hit_unique {i j : Occ r} {n : ℕ} (hi : Hit L r i n) (hj : Hit L r j n) : i = j := by
  unfold Hit at hi hj
  rw [len_occ] at hi hj
  rcases lt_trichotomy (lab r i) (lab r j) with h | h | h
  · exact absurd (hi.2.2.trans_le (pre_add_le h)) hj.2.1.not_gt
  · exact H.inj i j h
  · exact absurd (hj.2.2.trans_le (pre_add_le h)) hi.2.1.not_gt

/-- Every interval contains a rational number of the list. -/
theorem exists_hit (i : Occ r) : ∃ n, Hit L r i n := by
  have h1 : pre L r i < pre L r i + L (ob r i) := ENNReal.lt_add_right (H.fin i).ne (H.pos i).ne'
  obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h1
  have h2 : (pre L r i).toReal < b := (ENNReal.lt_ofReal_iff_toReal_lt (H.fin i).ne).1 hb1
  obtain ⟨q, hq⟩ := (TopologicalSpace.denseRange_denseSeq ℚ).exists_mem_open
    (isOpen_Ioo.preimage Rat.continuous_coe_real : IsOpen ((fun q : ℚ => (q : ℝ)) ⁻¹' Ioo (pre L r i).toReal b)) (exists_rat_btwn h2)
  have h3 : (pre L r i).toReal < Anc.ratSeq q := hq.1
  refine ⟨q, ENNReal.toReal_nonneg.trans_lt h3, (ENNReal.lt_ofReal_iff_toReal_lt (H.fin i).ne).2 h3, ?_⟩
  rw [len_occ]
  exact (ENNReal.ofReal_le_ofReal hq.2.le).trans_lt hb2

theorem exists_first (i : Occ r) : ∃ n, First L r n i :=
  ⟨Nat.find (exists_hit H i), i.2, Nat.find_spec (exists_hit H i), fun _ h => Nat.find_min (exists_hit H i) h⟩

theorem first_unique {n i j : ℕ} (hi : First L r n i) (hj : First L r n j) : i = j :=
  congrArg Subtype.val (hit_unique H (i := ⟨i, hi.1⟩) (j := ⟨j, hj.1⟩) hi.2.1 hj.2.1)

end

theorem first_index {L : X → ℝ≥0∞} {r : RawChain X} {n m i : ℕ} (hi : First L r n i) (hj : First L r m i) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd hi.2.1 (hj.2.2 n h)
  · exact h
  · exact absurd hj.2.1 (hi.2.2 m h)

theorem tidy_iso {L : X → ℝ≥0∞} {M : Y → ℝ≥0∞} {r : RawChain X} {s : RawChain Y} (e : Occ r ≃ Occ s)
    (hL : ∀ j, L (ob r j) = M (ob s (e j))) (hlt : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) (H : Tidy L r) :
    Tidy M s where
  pos i := by have := H.pos (e.symm i); rwa [hL, e.apply_symm_apply] at this
  fin i := by have := H.fin (e.symm i); rwa [pre_iso e hL hlt, e.apply_symm_apply] at this
  inj i j h := by
    have h1 := H.inj (e.symm i) (e.symm j) ?_
    · exact e.symm.injective h1
    refine le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)
    · rw [hlt, e.apply_symm_apply, e.apply_symm_apply, h] at h'; exact lt_irrefl _ h'
    · rw [hlt, e.apply_symm_apply, e.apply_symm_apply, h] at h'; exact lt_irrefl _ h'

/-! ## Change of the objects -/

/-- The entries of `r.map f` are those of `r`. -/
def occMap (f : X → Y) (r : RawChain X) : Occ r ≃ Occ (r.map f) :=
  Equiv.subtypeEquivRight fun n => by simp [RawChain.map]

theorem lab_map (f : X → Y) (r : RawChain X) (i : ℕ) : lab (r.map f) i = lab r i := by
  unfold lab RawChain.map; cases r i <;> rfl

theorem ob_map (f : X → Y) (r : RawChain X) (i : Occ r) : ob (r.map f) (occMap f r i) = f (ob r i) := by
  have h : (r.map f) i = some (lab r i, f (ob r i)) := by unfold RawChain.map; rw [eq_some r i]; rfl
  have h' := eq_some (r.map f) (occMap f r i)
  have e : ((occMap f r i : Occ (r.map f)) : ℕ) = i := rfl
  rw [e, h] at h'
  exact (congrArg Prod.snd (Option.some.inj h')).symm

theorem tidy_map {L : X → ℝ≥0∞} {M : Y → ℝ≥0∞} (f : X → Y) (r : RawChain X) (hL : ∀ j, L (ob r j) = M (f (ob r j))) :
    Tidy L r → Tidy M (r.map f) :=
  tidy_iso (occMap f r) (fun j => by rw [ob_map, hL]) fun i j => by
    rw [lab_map, lab_map]; exact Iff.rfl

theorem fieldAt_occ (r : RawChain HField) (i : Occ r) : fieldAt r i = ob r i := by
  unfold fieldAt; rw [eq_some r i]; rfl

theorem prefixLen_eq (γ : ℝ) (r : RawChain HField) (s : Side) (i : ℕ) : Anc.prefixLen γ r s i = pre (fun h => bankTotal γ h s) r i := by
  unfold Anc.prefixLen pre
  refine tsum_congr fun j => ?_
  by_cases h : (r j).isSome
  · have := len_occ (fun h => bankTotal γ h s) r ⟨j, h⟩
    simp only at this
    rw [this, ← fieldAt_occ]
  · simp [h]

theorem holds_iff (γ : ℝ) (r : RawChain HField) (i : Occ r) (n : ℕ) :
    Anc.Holds γ r i n ↔ Hit (fun h => bankTotal γ h .left) r i n := by
  unfold Anc.Holds Hit Anc.endLen
  rw [prefixLen_eq, len_occ, fieldAt_occ]

end MoT.S05M5
