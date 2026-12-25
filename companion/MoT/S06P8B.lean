import MoT.Sk06Def

/-!
# 6.P8, part B: the enumeration `nthTime` of a set of times, and the enumeration of a subset

`IsNth A k t`: `t ∈ A` has exactly `k` predecessors in `A`. Then `nthTime A k = t`; the converse holds for sets which are finite in each `[0,T]`
and for sets for which `nthTime` is attained and never stops.
(The letter A is not used for a part of `S06P8`: `S06P8A` is the prefix of another piece.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S06P8

open Sk06

/-- `t` is an element of `A` with exactly `k` predecessors in `A`. -/
def IsNth (A : Set ℝ≥0) (k : ℕ) (t : ℝ≥0) : Prop := t ∈ A ∧ {s ∈ A | s < t}.Finite ∧ {s ∈ A | s < t}.ncard = k

variable {A : Set ℝ≥0} {k m : ℕ} {t u : ℝ≥0}

theorem IsNth.unique (h : IsNth A k t) (h' : IsNth A m t) : k = m := h.2.2.symm.trans h'.2.2

/-- The predecessor. -/
theorem IsNth.pred (h : IsNth A (k + 1) t) : ∃ u, IsNth A k u ∧ u < t ∧ ∀ s ∈ A, s < t → s ≤ u := by
  obtain ⟨-, hf, hc⟩ := h
  have hne : {s ∈ A | s < t}.Nonempty := by
    rw [← Set.ncard_pos hf]; omega
  obtain ⟨u, hu, hmax⟩ := hf.exists_maximalFor id _ hne
  have hmax' : ∀ s ∈ A, s < t → s ≤ u := fun s hs hst => by
    by_contra h
    exact h (hmax (show s ∈ {s ∈ A | s < t} from ⟨hs, hst⟩) (not_le.1 h).le)
  have e : {s ∈ A | s < t} = insert u {s ∈ A | s < u} := by
    ext s
    simp only [mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (hmax' s h1 h2).eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact h ▸ hu
      · exact ⟨h1, h2.trans hu.2⟩
  have hf' : {s ∈ A | s < u}.Finite := hf.subset fun s hs => ⟨hs.1, hs.2.trans hu.2⟩
  refine ⟨u, ⟨hu.1, hf', ?_⟩, hu.2, hmax'⟩
  rw [e, Set.ncard_insert_of_notMem (fun h => lt_irrefl _ h.2) hf'] at hc
  omega

theorem IsNth.nthTime_eq (h : IsNth A k t) : nthTime A k = t := by
  induction k generalizing t with
  | zero =>
    have he : {s ∈ A | s < t} = ∅ := (Set.ncard_eq_zero h.2.1).1 h.2.2
    refine IsLeast.csInf_eq ⟨⟨t, h.1, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.2 (not_lt.1 fun hst => (eq_empty_iff_forall_notMem.1 he s) ⟨hs, hst⟩)
  | succ k ih =>
    obtain ⟨u, hu, hut, hmax⟩ := h.pred
    show sInf _ = _
    refine IsLeast.csInf_eq ⟨⟨t, ⟨h.1, by rw [ih hu]; exact WithTop.coe_lt_coe.2 hut⟩, rfl⟩, ?_⟩
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    rw [ih hu, WithTop.coe_lt_coe] at hs'
    exact WithTop.coe_le_coe.2 (not_lt.1 fun hst => (hmax s hs hst).not_gt hs')

theorem nthTime_succ (A : Set ℝ≥0) (k : ℕ) :
    nthTime A (k + 1) = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t ∈ A | nthTime A k < t}) := rfl

theorem nthTime_top_succ (h : nthTime A k = ⊤) : nthTime A (k + 1) = ⊤ := by
  have e : {t ∈ A | nthTime A k < (t : WithTop ℝ≥0)} = ∅ := by
    exact eq_empty_iff_forall_notMem.2 fun t ht => not_top_lt (h ▸ ht.2)
  rw [nthTime_succ, e, image_empty]
  exact sInf_empty

theorem nthTime_top_mono (h : nthTime A k = ⊤) (hkm : k ≤ m) : nthTime A m = ⊤ := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact nthTime_top_succ ih

/-- One step of the enumeration, if the infimum is attained in the right set. -/
theorem IsNth.succ (h : IsNth A k u) (ht : t ∈ A) (hut : u < t) (e : nthTime A (k + 1) = t) : IsNth A (k + 1) t := by
  have hs : {s ∈ A | s < t} = insert u {s ∈ A | s < u} := by
    ext s
    simp only [mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy s u with h3 | h3 | h3
      · exact Or.inr ⟨h1, h3⟩
      · exact Or.inl h3
      · exfalso
        have : nthTime A (k + 1) ≤ (s : WithTop ℝ≥0) := by
          refine sInf_le ⟨s, ⟨h1, ?_⟩, rfl⟩
          rw [h.nthTime_eq]; exact WithTop.coe_lt_coe.2 h3
        rw [e, WithTop.coe_le_coe] at this
        exact this.not_gt h2
    · rintro (h1 | ⟨h1, h2⟩)
      · exact h1 ▸ ⟨h.1, hut⟩
      · exact ⟨h1, h2.trans hut⟩
  refine ⟨ht, hs ▸ h.2.1.insert u, ?_⟩
  rw [hs, Set.ncard_insert_of_notMem (fun h => lt_irrefl _ h.2) h.2.1, h.2.2]

theorem isNth_zero (ht : t ∈ A) (e : nthTime A 0 = t) : IsNth A 0 t := by
  have hs : {s ∈ A | s < t} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun s hs => ?_
    have : nthTime A 0 ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s, hs.1, rfl⟩
    rw [e, WithTop.coe_le_coe] at this
    exact this.not_gt hs.2
  exact ⟨ht, by rw [hs]; exact finite_empty, by rw [hs]; exact ncard_empty _⟩

/-- The enumeration is attained and never stops. -/
theorem isNth_of_attained (h : ∀ k, ∃ t ∈ A, nthTime A k = (t : WithTop ℝ≥0)) (hne : ∀ k, nthTime A k ≠ nthTime A (k + 1)) (k : ℕ) :
    ∃ t, IsNth A k t := by
  induction k with
  | zero => obtain ⟨t, ht, e⟩ := h 0; exact ⟨t, isNth_zero ht e⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨t, ht, e⟩ := h (k + 1)
    refine ⟨t, hu.succ ht ?_ e⟩
    have h1 : (u : WithTop ℝ≥0) ≤ t := by
      rw [← e]
      refine le_sInf ?_
      rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
      rw [hu.nthTime_eq] at hs; exact hs.le
    have h2 := hne k
    rw [hu.nthTime_eq, e] at h2
    exact lt_of_le_of_ne (WithTop.coe_le_coe.1 h1) fun h => h2 (by rw [h])

/-- If two consecutive values agree, the enumeration is constant from there. -/
theorem nthTime_const (h : nthTime A k = nthTime A (k + 1)) (hkm : k ≤ m) : nthTime A m = nthTime A k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [nthTime_succ, ih, ← nthTime_succ, h]

/-- A set which is finite in each `[0,T]` has a first element in each nonempty part. -/
theorem exists_isLeast (hA : ∀ T : ℝ≥0, (A ∩ Iic T).Finite) {B : Set ℝ≥0} (hB : B ⊆ A) (hne : B.Nonempty) :
    ∃ t, IsLeast B t := by
  obtain ⟨T, hT⟩ := hne
  have hf : (B ∩ Iic T).Finite := (hA T).subset (inter_subset_inter_left _ hB)
  obtain ⟨t, ht, hmin⟩ := hf.exists_minimalFor id _ ⟨T, hT, le_refl T⟩
  refine ⟨t, ht.1, fun s hs => ?_⟩
  by_contra h
  have h := not_le.1 h
  exact h.not_ge (hmin (show s ∈ B ∩ Iic T from ⟨hs, h.le.trans ht.2⟩) h.le)

theorem sInf_coe_cases (hA : ∀ T : ℝ≥0, (A ∩ Iic T).Finite) {B : Set ℝ≥0} (hB : B ⊆ A)
    (h : sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' B) ≠ ⊤) :
    ∃ t ∈ B, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' B) = t := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [image_empty] at h; exact absurd sInf_empty h
  · obtain ⟨t, ht⟩ := exists_isLeast hA hB hne
    refine ⟨t, ht.1, IsLeast.csInf_eq ⟨⟨t, ht.1, rfl⟩, ?_⟩⟩
    rintro _ ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.2 (ht.2 hs)

/-- The enumeration of a set which is finite in each `[0,T]`. -/
theorem isNth_of_ne_top (hA : ∀ T : ℝ≥0, (A ∩ Iic T).Finite) (h : nthTime A k ≠ ⊤) : ∃ t, IsNth A k t := by
  induction k with
  | zero =>
    obtain ⟨t, ht, e⟩ := sInf_coe_cases hA subset_rfl h
    exact ⟨t, isNth_zero ht e⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih fun h' => h (nthTime_top_succ h')
    obtain ⟨t, ht, e⟩ := sInf_coe_cases hA (sep_subset A _) h
    refine ⟨t, hu.succ ht.1 ?_ e⟩
    have := ht.2
    rw [hu.nthTime_eq] at this
    exact WithTop.coe_lt_coe.1 this

theorem isNth_of_mem (hA : ∀ T : ℝ≥0, (A ∩ Iic T).Finite) (ht : t ∈ A) : ∃ k, IsNth A k t :=
  ⟨_, ht, (hA t).subset fun _ hs => ⟨hs.1, hs.2.le⟩, rfl⟩

/-! ## A subset -/

/-- The number of predecessors with a property is a count over the enumeration. -/
theorem ncard_eq_count {p : ℝ≥0 → Prop} {q : ℕ → Prop} (hq : ∀ j t, IsNth A j t → j < m → (q j ↔ p t)) (h : IsNth A m t) :
    {s ∈ A | s < t ∧ p s}.ncard = Nat.count q m := by
  induction m generalizing t with
  | zero =>
    have he : {s ∈ A | s < t} = ∅ := (Set.ncard_eq_zero h.2.1).1 h.2.2
    rw [Nat.count_zero, show {s ∈ A | s < t ∧ p s} = ∅ from eq_empty_iff_forall_notMem.2 fun s hs =>
      (eq_empty_iff_forall_notMem.1 he s) ⟨hs.1, hs.2.1⟩, ncard_empty]
  | succ m ih =>
    obtain ⟨u, hu, hut, hmax⟩ := h.pred
    have h1 := ih (fun j t hj hjm => hq j t hj (hjm.trans (Nat.lt_succ_self m))) hu
    have h2 := hq m u hu (Nat.lt_succ_self m)
    have hf : {s ∈ A | s < u ∧ p s}.Finite := hu.2.1.subset fun s hs => ⟨hs.1, hs.2.1⟩
    rw [Nat.count_succ]
    split_ifs with hc
    · have e : {s ∈ A | s < t ∧ p s} = insert u {s ∈ A | s < u ∧ p s} := by
        ext s
        simp only [mem_ofPred_eq, mem_insert_iff]
        constructor
        · rintro ⟨a, b, c⟩
          rcases (hmax s a b).eq_or_lt with h | h
          · exact Or.inl h
          · exact Or.inr ⟨a, h, c⟩
        · rintro (h | ⟨a, b, c⟩)
          · exact h ▸ ⟨hu.1, hut, h2.1 hc⟩
          · exact ⟨a, b.trans hut, c⟩
      rw [e, Set.ncard_insert_of_notMem (fun h => lt_irrefl _ h.2.1) hf, h1]
    · have e : {s ∈ A | s < t ∧ p s} = {s ∈ A | s < u ∧ p s} := by
        ext s
        simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨a, b, c⟩
          rcases (hmax s a b).eq_or_lt with h | h
          · exact absurd (h2.2 (h ▸ c)) hc
          · exact ⟨a, h, c⟩
        · rintro ⟨a, b, c⟩
          exact ⟨a, b.trans hut, c⟩
      rw [e, h1, add_zero]

/-- **Thinning.** The members `g ∈ B` have a time `e g` in `A` and a time `e' g` in `A'`, in the same order; the times `e g` are those of `A` with the property `p`,
the times `e' g` are all of `A'`. The place of `e' g` in `A'` is the number of places with the property before `e g`. -/
theorem IsNth.thin {G : Type*} {B : Set G} {e e' : G → ℝ≥0} {A' : Set ℝ≥0} {p : ℝ≥0 → Prop} {q : ℕ → Prop} {g : G}
    (hA : e '' B = {t ∈ A | p t}) (hA' : e' '' B = A') (hi : InjOn e B) (hi' : InjOn e' B)
    (ho : ∀ g₁ ∈ B, ∀ g₂ ∈ B, e g₁ < e g₂ ↔ e' g₁ < e' g₂) (hg : g ∈ B) (h : IsNth A m (e g))
    (hq : ∀ j t, IsNth A j t → j < m → (q j ↔ p t)) : IsNth A' (Nat.count q m) (e' g) := by
  have e1 : {s ∈ A | s < e g ∧ p s} = e '' {g₁ ∈ B | e g₁ < e g} := by
    ext s
    constructor
    · rintro ⟨a, b, c⟩
      obtain ⟨g₁, h1, rfl⟩ := hA.symm.subset (show s ∈ {t ∈ A | p t} from ⟨a, c⟩)
      exact ⟨g₁, ⟨h1, b⟩, rfl⟩
    · rintro ⟨g₁, ⟨h1, h2⟩, rfl⟩
      have := hA.subset ⟨g₁, h1, rfl⟩
      exact ⟨this.1, h2, this.2⟩
  have e2 : {s ∈ A' | s < e' g} = e' '' {g₁ ∈ B | e g₁ < e g} := by
    ext s
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨g₁, h1, rfl⟩ := hA'.symm.subset a
      exact ⟨g₁, ⟨h1, (ho g₁ h1 g hg).2 b⟩, rfl⟩
    · rintro ⟨g₁, ⟨h1, h2⟩, rfl⟩
      exact ⟨hA'.subset ⟨g₁, h1, rfl⟩, (ho g₁ h1 g hg).1 h2⟩
  have hs : {g₁ ∈ B | e g₁ < e g} ⊆ B := sep_subset _ _
  have hf : (e '' {g₁ ∈ B | e g₁ < e g}).Finite := by
    rw [← e1]; exact h.2.1.subset fun s hs => ⟨hs.1, hs.2.1⟩
  refine ⟨hA'.subset ⟨g, hg, rfl⟩, ?_, ?_⟩
  · rw [e2]; exact (hf.of_finite_image (hi.mono hs)).image _
  · rw [← ncard_eq_count hq h, e1, e2, (hi.mono hs).ncard_image, (hi'.mono hs).ncard_image]

end MoT.S06P8
