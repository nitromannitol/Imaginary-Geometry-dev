import MoT.Sk06Def
import MoT.Sk04Def

/-!
# 6.P8a, part C: the entry number `k` in the order of the labels (no probability)

`Sk04.IsNth` counts the smaller labels, `Sk06.IsPick` takes the `k`-th point of the set of labels (`nthTime`). For a chain with positive, different labels
they are the same entry.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8A

open Anc6 Sk06

/-- The least element of a set of times, as an element of `[0,∞]`. -/
theorem sInf_coe {A : Set ℝ≥0} {s : ℝ≥0} (h : IsLeast A s) : sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' A) = s :=
  IsLeast.csInf_eq ⟨⟨s, h.1, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.2 (h.2 ht)⟩

/-- A point with exactly `k` smaller points is the point number `k`. -/
theorem nthTime_eq {A : Set ℝ≥0} : ∀ (k : ℕ) {s : ℝ≥0}, s ∈ A → {t ∈ A | t < s}.Finite → {t ∈ A | t < s}.ncard = k → nthTime A k = s
  | 0, s, hs, hf, hn => by
    have h0 : {t ∈ A | t < s} = ∅ := (Set.ncard_eq_zero hf).1 hn
    refine sInf_coe ⟨hs, fun t ht => ?_⟩
    by_contra h
    exact (h0 ▸ (⟨ht, not_le.1 h⟩ : t ∈ {t ∈ A | t < s}) : t ∈ (∅ : Set ℝ≥0))
  | k + 1, s, hs, hf, hn => by
    have hne : {t ∈ A | t < s}.Nonempty := by
      rw [← Set.ncard_pos hf]; omega
    obtain ⟨m, hm, hmax⟩ := hf.exists_maximalFor id _ hne
    have hmax' : ∀ t ∈ A, t < s → t ≤ m := fun t h1 h2 => by
      by_contra h
      exact h (hmax ⟨h1, h2⟩ (not_le.1 h).le)
    have e : {t ∈ A | t < m} = {t ∈ A | t < s} \ {m} := by
      ext t
      exact ⟨fun h => ⟨⟨h.1, h.2.trans hm.2⟩, h.2.ne⟩, fun h => ⟨h.1.1, lt_of_le_of_ne (hmax' t h.1.1 h.1.2) h.2⟩⟩
    have ih : nthTime A k = m := nthTime_eq k hm.1 (by rw [e]; exact hf.sdiff) (by
      rw [e, Set.ncard_sdiff_singleton_of_mem hm, hn]; rfl)
    show sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t ∈ A | nthTime A k < t}) = s
    rw [ih]
    refine sInf_coe ⟨⟨hs, WithTop.coe_lt_coe.2 hm.2⟩, fun t ht => ?_⟩
    by_contra h
    exact absurd (WithTop.coe_lt_coe.1 ht.2) (not_lt.2 (hmax' t ht.1 (not_le.1 h)))

/-- The conditions on the labels: nonnegative and different. -/
structure GoodLab (r : RawChain HField) : Prop where
  nonneg : ∀ i, (r i).isSome → 0 ≤ lab r i
  inj : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j

variable {γ ρ : ℝ} {r : RawChain HField} {A : Set HField}

/-- **The entry number `k` among the marks in `A` is the `k`-th bead which reaches `ρ`**, if `A` is, on this chain, the set "reaches `ρ`". -/
theorem isPick_of_isNth (hr : GoodLab r) (hA : ∀ i, (r i).isSome → (fieldAt r i ∈ A ↔ Reaches γ ρ (fieldAt r i))) {k i : ℕ}
    (h : Sk04.IsNth r A k i) : IsPick γ ρ r k i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, (hA i h1).1 h2, Eq.symm ?_⟩
  have e : {t ∈ upSet γ ρ r | t < (lab r i).toNNReal} =
      (fun j => (lab r j).toNNReal) '' {j | (r j).isSome ∧ fieldAt r j ∈ A ∧ lab r j < lab r i} := by
    ext t
    constructor
    · rintro ⟨⟨j, a1, rfl, a2⟩, a3⟩
      exact ⟨j, ⟨a1, (hA j a1).2 a2, (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hr.nonneg j a1)).1 a3⟩, rfl⟩
    · rintro ⟨j, ⟨a1, a2, a3⟩, rfl⟩
      exact ⟨⟨j, a1, rfl, (hA j a1).1 a2⟩, (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hr.nonneg j a1)).2 a3⟩
  refine nthTime_eq k ⟨i, h1, rfl, (hA i h1).1 h2⟩ (by rw [e]; exact h3.image _) ?_
  rw [e, Set.InjOn.ncard_image, h4]
  intro j hj l hl hjl
  exact hr.inj j l hj.1 hl.1 ((Real.toNNReal_eq_toNNReal_iff (hr.nonneg j hj.1) (hr.nonneg l hl.1)).1 hjl)

theorem isPick_unique (hr : GoodLab r) {k i j : ℕ} (hi : IsPick γ ρ r k i) (hj : IsPick γ ρ r k j) : i = j := by
  have h := WithTop.coe_injective (hi.2.2.trans hj.2.2.symm)
  exact hr.inj i j hi.1 hj.1 ((Real.toNNReal_eq_toNNReal_iff (hr.nonneg i hi.1) (hr.nonneg j hj.1)).1 h)

/-- If the list of the marks in `A` has an entry `k`, the `k`-th bead exists and its mark is the recentered entry. -/
theorem chainMark_eq (hr : GoodLab r) (hA : ∀ i, (r i).isSome → (fieldAt r i ∈ A ↔ Reaches γ ρ (fieldAt r i))) {k : ℕ}
    (h : (Sk04.nthIn r A k).isSome) : ∃ i, IsPick γ ρ r k i ∧ (r i).isSome ∧ fieldAt r i ∈ A ∧ Sk04.nthIn r A k = some (fieldAt r i) ∧
      chainMark γ ρ r k = recenter ρ (toStrip γ (fieldAt r i)) := by
  by_cases hex : ∃ i, Sk04.IsNth r A k i
  · have h1 := hex.choose_spec
    have h2 := isPick_of_isNth hr hA h1
    refine ⟨_, h2, h1.1, h1.2.1, by unfold Sk04.nthIn; rw [dite_eq_left hex], ?_⟩
    have hex' : ∃ i, IsPick γ ρ r k i := ⟨_, h2⟩
    unfold chainMark
    rw [dite_eq_left hex', isPick_unique hr hex'.choose_spec h2]
  · unfold Sk04.nthIn at h
    rw [dite_eq_right hex] at h
    exact absurd h (by simp)

end MoT.S06P8A
