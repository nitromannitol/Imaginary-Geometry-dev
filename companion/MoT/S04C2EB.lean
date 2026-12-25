import MoT.Sk04Def

/-!
# The marks in a set, listed in the order of the labels: deterministic part

`Nice r A`: the entries with mark in `A` have different labels, and below each there are finitely many. Then `nthIn r A k = some h` says that `h` is the mark
of the entry with rank `k` (`nthIn_eq_some`); the list does not depend on the enumeration (`nthIn_same`), and the list for a smaller set is the sublist
(`nthOf_nthIn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT.Sk04
open scoped Classical

namespace MoT.S04C2E

/-- The entries with mark in `A`. -/
def ent (r : RawChain HField) (A : Set HField) : Set ℕ := {j | (r j).isSome ∧ fieldAt r j ∈ A}

/-- The entries with mark in `A` and label smaller than that of `i`. -/
def below (r : RawChain HField) (A : Set HField) (i : ℕ) : Set ℕ := {j | (r j).isSome ∧ fieldAt r j ∈ A ∧ lab r j < lab r i}

/-- The place of the entry `i` in the list. -/
def rk (r : RawChain HField) (A : Set HField) (i : ℕ) : ℕ := (below r A i).ncard

structure Nice (r : RawChain HField) (A : Set HField) : Prop where
  inj : InjOn (lab r) (ent r A)
  fin : ∀ i ∈ ent r A, (below r A i).Finite

theorem below_eq (r : RawChain HField) (A : Set HField) (i : ℕ) : below r A i = {j ∈ ent r A | lab r j < lab r i} := by
  ext j; simp [below, ent, and_assoc]

theorem below_sub (r : RawChain HField) (A : Set HField) (i : ℕ) : below r A i ⊆ ent r A := fun _ hj => ⟨hj.1, hj.2.1⟩

theorem ent_mono (r : RawChain HField) {A A' : Set HField} (h : A ⊆ A') : ent r A ⊆ ent r A' := fun _ hj => ⟨hj.1, h hj.2⟩

variable {r : RawChain HField} {A : Set HField}

theorem Nice.isNth (H : Nice r A) {k i : ℕ} : IsNth r A k i ↔ i ∈ ent r A ∧ rk r A i = k :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, H.fin i h.1, h.2⟩⟩

theorem Nice.rk_lt (H : Nice r A) {i j : ℕ} (hi : i ∈ ent r A) (hj : j ∈ ent r A) : rk r A i < rk r A j ↔ lab r i < lab r j := by
  have key : ∀ {i j : ℕ}, i ∈ ent r A → j ∈ ent r A → lab r i < lab r j → rk r A i < rk r A j := by
    intro i j hi hj h
    refine ncard_lt_ncard ⟨fun m hm => ⟨hm.1, hm.2.1, hm.2.2.trans h⟩, fun hs => ?_⟩ (H.fin j hj)
    exact lt_irrefl _ (hs (show i ∈ below r A j from ⟨hi.1, hi.2, h⟩)).2.2
  refine ⟨fun h => ?_, key hi hj⟩
  rcases lt_trichotomy (lab r i) (lab r j) with h1 | h1 | h1
  · exact h1
  · rw [H.inj hi hj h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (h.trans (key hj hi h1)) (lt_irrefl _)

theorem Nice.rk_inj (H : Nice r A) : InjOn (rk r A) (ent r A) := by
  intro i hi j hj h
  refine H.inj hi hj (le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_))
  · exact absurd ((H.rk_lt hj hi).2 h1) (by rw [h]; exact lt_irrefl _)
  · exact absurd ((H.rk_lt hi hj).2 h1) (by rw [h]; exact lt_irrefl _)

/-- The entries below `i` fill the places below that of `i`. -/
theorem Nice.exists_rk (H : Nice r A) {i : ℕ} (hi : i ∈ ent r A) {k : ℕ} (hk : k < rk r A i) : ∃ j ∈ ent r A, rk r A j = k := by
  have h1 : rk r A '' below r A i ⊆ Iio (rk r A i) := by
    rintro _ ⟨j, hj, rfl⟩
    exact (H.rk_lt ⟨hj.1, hj.2.1⟩ hi).2 hj.2.2
  have h2 : (rk r A '' below r A i).ncard = rk r A i := InjOn.ncard_image (H.rk_inj.mono (below_sub r A i))
  have h3 : rk r A '' below r A i = Iio (rk r A i) :=
    eq_of_subset_of_ncard_le h1 (by rw [h2, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]) (finite_Iio _)
  obtain ⟨j, hj, rfl⟩ := h3.symm.subset (show k ∈ Iio _ from hk)
  exact ⟨j, ⟨hj.1, hj.2.1⟩, rfl⟩

theorem Nice.nthIn_rk (H : Nice r A) {i : ℕ} (hi : i ∈ ent r A) : nthIn r A (rk r A i) = some (fieldAt r i) := by
  have h : ∃ j, IsNth r A (rk r A i) j := ⟨i, H.isNth.2 ⟨hi, rfl⟩⟩
  have h1 := H.isNth.1 h.choose_spec
  rw [nthIn, dite_eq_left h, H.rk_inj h1.1 hi h1.2]

theorem Nice.nthIn_eq_some (H : Nice r A) {k : ℕ} {h : HField} : nthIn r A k = some h ↔ ∃ i ∈ ent r A, rk r A i = k ∧ fieldAt r i = h := by
  constructor
  · intro e
    by_cases hx : ∃ j, IsNth r A k j
    · obtain ⟨i, hi'⟩ := hx
      obtain ⟨hi, rfl⟩ := H.isNth.1 hi'
      rw [H.nthIn_rk hi] at e
      exact ⟨i, hi, rfl, Option.some.inj e⟩
    · rw [nthIn, dite_eq_right hx] at e; cases e
  · rintro ⟨i, hi, rfl, rfl⟩; exact H.nthIn_rk hi

/-! ## The enumeration does not matter -/

theorem some_eq {r : RawChain HField} {i : ℕ} (h : (r i).isSome) : r i = some (lab r i, fieldAt r i) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [lab, fieldAt, hp]

theorem lab_field {r : RawChain HField} {i : ℕ} {p : ℝ × HField} (h : r i = some p) : lab r i = p.1 ∧ fieldAt r i = p.2 := by
  simp [lab, fieldAt, h]

theorem samePoints_symm {X : Type} {r s : ℕ → Option X} (h : SamePoints r s) : SamePoints s r := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun n => ?_⟩
  have := he (e.symm n)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

theorem nice_same {s : RawChain HField} (hs : SamePoints r s) (H : Nice r A) :
    Nice s A ∧ ∀ k h, nthIn r A k = some h → nthIn s A k = some h := by
  obtain ⟨e, he⟩ := hs
  have h1 : ∀ n, lab r n.1 = lab s (e n).1 ∧ fieldAt r n.1 = fieldAt s (e n).1 := by
    intro n
    have h2 := he n
    have h3 := lab_field (Option.some_get n.2).symm
    have h4 := lab_field (Option.some_get (e n).2).symm
    rw [h3.1, h3.2, h4.1, h4.2, h2]; exact ⟨rfl, rfl⟩
  have h5 : ∀ j, (s j).isSome → ∃ n, (e n).1 = j := fun j hj => ⟨e.symm ⟨j, hj⟩, by simp⟩
  have hb : ∀ n, below s A (e n).1 = (fun j : ℕ => if h : (r j).isSome then (e ⟨j, h⟩).1 else 0) '' below r A n.1 := by
    intro n
    ext j
    constructor
    · rintro ⟨a, b, c⟩
      obtain ⟨m, rfl⟩ := h5 j a
      refine ⟨m.1, ⟨m.2, by rw [(h1 m).2]; exact b, by rw [(h1 m).1, (h1 n).1]; exact c⟩, by simp [m.2]⟩
    · rintro ⟨j, ⟨a, b, c⟩, rfl⟩
      have h2 := h1 ⟨j, a⟩
      simp only [a, dite_true]
      exact ⟨(e ⟨j, a⟩).2, by rw [← h2.2]; exact b, by rw [← h2.1, ← (h1 n).1]; exact c⟩
  have hent : ∀ n, (e n).1 ∈ ent s A ↔ n.1 ∈ ent r A := fun n =>
    ⟨fun h => ⟨n.2, by rw [(h1 n).2]; exact h.2⟩, fun h => ⟨(e n).2, by rw [← (h1 n).2]; exact h.2⟩⟩
  have Hs : Nice s A := by
    refine ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩
    · obtain ⟨n, rfl⟩ := h5 i hi.1
      obtain ⟨m, rfl⟩ := h5 j hj.1
      rw [← (h1 n).1, ← (h1 m).1] at hij
      rw [Subtype.ext (H.inj ((hent n).1 hi) ((hent m).1 hj) hij)]
    · obtain ⟨n, rfl⟩ := h5 i hi.1
      rw [hb]; exact (H.fin _ ((hent n).1 hi)).image _
  refine ⟨Hs, fun k h hk => ?_⟩
  obtain ⟨i, hi, rfl, rfl⟩ := H.nthIn_eq_some.1 hk
  refine Hs.nthIn_eq_some.2 ⟨(e ⟨i, hi.1⟩).1, (hent _).2 hi, ?_, (h1 ⟨i, hi.1⟩).2.symm⟩
  rw [rk, hb, InjOn.ncard_image]
  · rfl
  · intro a ha b hb' hab
    simp only [ha.1, hb'.1, dite_true] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))

theorem nthIn_same {s : RawChain HField} (hs : SamePoints r s) (H : Nice r A) : nthIn r A = nthIn s A := by
  funext k
  refine Option.ext fun h => ⟨(nice_same hs H).2 k h, (nice_same (samePoints_symm hs) (nice_same hs H).1).2 k h⟩

/-! ## The sublist -/

/-- A list as a chain; the labels are the places. -/
def asChain (x : ℕ → Option HField) : RawChain HField := fun j => (x j).map fun h => ((j : ℝ), h)

variable {A' : Set HField}

theorem Nice.mono (H : Nice r A') (h : A ⊆ A') : Nice r A :=
  ⟨H.inj.mono fun i (hi : i ∈ ent r A) => show i ∈ ent r A' from ⟨hi.1, h hi.2⟩, fun i hi => (H.fin i ⟨hi.1, h hi.2⟩).subset fun _ hj => ⟨hj.1, h hj.2.1, hj.2.2⟩⟩

theorem nice_asChain (x : ℕ → Option HField) (A : Set HField) : Nice (asChain x) A := by
  have h1 : ∀ i ∈ ent (asChain x) A, lab (asChain x) i = i := by
    intro i hi
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hi.1
    rw [(lab_field hp).1]
    simp only [asChain, Option.map_eq_some_iff] at hp
    obtain ⟨h, -, rfl⟩ := hp; rfl
  refine ⟨fun i hi j hj h => by rw [h1 i hi, h1 j hj] at h; exact_mod_cast h, fun i hi => (finite_Iio i).subset fun j hj => ?_⟩
  have h2 := hj.2.2
  rw [h1 i hi, h1 j ⟨hj.1, hj.2.1⟩] at h2
  exact_mod_cast h2

theorem Nice.ent_asChain (H : Nice r A') (h : A ⊆ A') : ent (asChain (nthIn r A')) A = rk r A' '' ent r A := by
  ext j
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 a
    rw [(lab_field hp).2] at b
    simp only [asChain, Option.map_eq_some_iff] at hp
    obtain ⟨g, hg, rfl⟩ := hp
    obtain ⟨i, hi, rfl, rfl⟩ := H.nthIn_eq_some.1 hg
    exact ⟨i, ⟨hi.1, b⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have e : asChain (nthIn r A') (rk r A' i) = some ((rk r A' i : ℝ), fieldAt r i) := by
      simp [asChain, H.nthIn_rk ⟨hi.1, h hi.2⟩]
    exact ⟨by rw [e]; rfl, by rw [(lab_field e).2]; exact hi.2⟩

/-- The entry `i` with mark in `A ⊆ A'` is, in the list for `A'`, at the place `rk r A' i`, and is there the entry number `rk r A i` among those in `A`. -/
theorem Nice.isNth_asChain (H : Nice r A') (h : A ⊆ A') {i : ℕ} (hi : i ∈ ent r A) :
    IsNth (asChain (nthIn r A')) A (rk r A i) (rk r A' i) ∧ fieldAt (asChain (nthIn r A')) (rk r A' i) = fieldAt r i := by
  have e : ∀ i ∈ ent r A, asChain (nthIn r A') (rk r A' i) = some ((rk r A' i : ℝ), fieldAt r i) := fun i hi => by
    simp [asChain, H.nthIn_rk ⟨hi.1, h hi.2⟩]
  refine ⟨(nice_asChain _ A).isNth.2 ⟨(H.ent_asChain h).symm.subset ⟨i, hi, rfl⟩, ?_⟩, (lab_field (e i hi)).2⟩
  have hb : below (asChain (nthIn r A')) A (rk r A' i) = rk r A' '' below r A i := by
    rw [below_eq, H.ent_asChain h, below_eq]
    ext j
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hj⟩
      rw [(lab_field (e m hm)).1, (lab_field (e i hi)).1] at hj
      exact ⟨m, ⟨hm, (H.rk_lt ⟨hm.1, h hm.2⟩ ⟨hi.1, h hi.2⟩).1 (Nat.cast_lt.1 hj)⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hj⟩, rfl⟩
      refine ⟨⟨m, hm, rfl⟩, ?_⟩
      rw [(lab_field (e m hm)).1, (lab_field (e i hi)).1]
      exact Nat.cast_lt.2 ((H.rk_lt ⟨hm.1, h hm.2⟩ ⟨hi.1, h hi.2⟩).2 hj)
  rw [rk, hb, InjOn.ncard_image (H.rk_inj.mono ((below_sub r A i).trans (ent_mono r h)))]
  rfl

/-- **The list for a smaller set is the sublist.** -/
theorem Nice.nthOf_nthIn (H : Nice r A') (h : A ⊆ A') : nthOf (nthIn r A') A = nthIn r A := by
  funext k
  refine Option.ext fun g => ?_
  change nthIn (asChain (nthIn r A')) A k = some g ↔ _
  rw [(nice_asChain _ A).nthIn_eq_some, (H.mono h).nthIn_eq_some]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (H.ent_asChain h).subset hj
    have h1 := H.isNth_asChain h hi
    exact ⟨i, hi, ((nice_asChain _ A).isNth.1 h1.1).2.symm, h1.2.symm⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    have h1 := H.isNth_asChain h hi
    exact ⟨_, ((nice_asChain _ A).isNth.1 h1.1).1, ((nice_asChain _ A).isNth.1 h1.1).2, h1.2⟩

end MoT.S04C2E
