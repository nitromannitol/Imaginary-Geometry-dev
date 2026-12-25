import Mathlib
import MoT.Sk15DefA

/-!
# 15.A41, part A: a Borel labelling of a chain

An object of the chain occupies the interval from its prefix to its prefix plus its size. `pick q` is the object whose interval contains `q`,
with its prefix as label; it depends only on the chain. Read along a dense sequence of levels `q`, each object once, this is a Borel choice of a
labelled chain (`canon`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Sk15

variable {X : Type} {f : X → ℝ≥0∞} {r s : RawChain X} {q L : ℝ≥0∞}

/-! ## Prefixes -/

/-- The prefix after an object is at most the prefix of every later one. -/
theorem pre_add (f : X → ℝ≥0∞) {n m : ℕ} (hn : (r n).isSome) (h : lab r n < lab r m) :
    rawPre f r n + entry f r n ≤ rawPre f r m := by
  have e : entry f r n = ∑' j, if j = n then entry f r n else 0 := (tsum_ite_eq n fun _ => entry f r n).symm
  rw [e]
  unfold rawPre
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j = n
  · subst hj; simp [hn, h]
  · rw [ite_eq_right hj, add_zero]
    by_cases h1 : (r j).isSome ∧ lab r j < lab r n
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans h⟩]
    · rw [ite_eq_right h1]; exact zero_le

theorem lab_trunc {n : ℕ} (hn : rawPre f r n < L) : lab (rawTrunc f L r) n = lab r n := by simp [lab, rawTrunc_eq hn]

theorem entry_trunc {n : ℕ} (hn : rawPre f r n < L) : entry f (rawTrunc f L r) n = entry f r n := by simp [entry, rawTrunc_eq hn]

theorem rawPre_trunc {n : ℕ} (hn : rawPre f r n < L) : rawPre f (rawTrunc f L r) n = rawPre f r n := by
  refine tsum_congr fun j => ?_
  by_cases hj : rawPre f r j < L
  · rw [lab_trunc hj, lab_trunc hn, entry_trunc hj, rawTrunc_eq hj]
  · have h1 : ¬ ((r j).isSome ∧ lab r j < lab r n) := fun h' => hj ((rawPre_mono f r h'.2.le).trans_lt hn)
    have h2 : ¬ (rawTrunc f L r j).isSome := fun h' => hj (rawTrunc_some.1 h').2
    rw [ite_eq_right h1, ite_eq_right fun h' => h2 h'.1]

/-! ## The object at a level -/

/-- The level `q` is in the interval of the object `n`. -/
def At (f : X → ℝ≥0∞) (q : ℝ≥0∞) (r : RawChain X) (n : ℕ) : Prop :=
  (r n).isSome ∧ rawPre f r n < q ∧ q < rawPre f r n + entry f r n

/-- The object `n` with its prefix as label. -/
def relab (f : X → ℝ≥0∞) (r : RawChain X) (n : ℕ) : Option (ℝ × X) := (r n).map fun p => ((rawPre f r n).toReal, p.2)

/-- The object at the level `q`, if there is exactly one. -/
def pick (f : X → ℝ≥0∞) (q : ℝ≥0∞) (r : RawChain X) : Option (ℝ × X) :=
  if H : ∃! n, At f q r n then relab f r H.choose else none

theorem pick_eq {n : ℕ} (h : At f q r n) (u : ∀ m, At f q r m → m = n) : pick f q r = relab f r n := by
  have H : ∃! n, At f q r n := ⟨n, h, u⟩
  rw [pick, dite_eq_left H, u _ H.choose_spec.1]

theorem pick_none (h : ¬ ∃! n, At f q r n) : pick f q r = none := dite_eq_right h

theorem entry_same (f : X → ℝ≥0∞) (e : {n // (r n).isSome} ≃ {n // (s n).isSome})
    (h1 : ∀ n : {n // (r n).isSome}, ((r n).get n.2).2 = ((s (e n)).get (e n).2).2) (n : {n // (r n).isSome}) :
    entry f r n.1 = entry f s (e n).1 := by
  rw [entry_eq f n.2, entry_eq f (e n).2, h1]

theorem relab_eq (f : X → ℝ≥0∞) {n : ℕ} (h : (r n).isSome) : relab f r n = some ((rawPre f r n).toReal, ((r n).get h).2) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [relab, hp]

theorem pick_same (h : SameChain r s) : pick f q r = pick f q s := by
  obtain ⟨e, h1, h2⟩ := h
  have hp := rawPre_same f e h1 h2
  have hA : ∀ n : {n // (r n).isSome}, At f q r n.1 ↔ At f q s (e n).1 := fun n => by
    simp only [At, hp n, entry_same f e h1 n, n.2, (e n).2]
  by_cases H : ∃ n, At f q r n ∧ ∀ m, At f q r m → m = n
  · obtain ⟨n, hn, hu⟩ := H
    have hn' := (hA ⟨n, hn.1⟩).1 hn
    have hu' : ∀ m, At f q s m → m = (e ⟨n, hn.1⟩).1 := fun m hm => by
      have h3 : At f q r (e.symm ⟨m, hm.1⟩).1 := (hA _).2 (by simpa using hm)
      have h4 : e.symm ⟨m, hm.1⟩ = ⟨n, hn.1⟩ := Subtype.ext (hu _ h3)
      rw [← h4]; simp
    rw [pick_eq hn hu, pick_eq hn' hu', relab_eq f hn.1, relab_eq f hn'.1]
    exact congrArg some (Prod.ext (congrArg ENNReal.toReal (hp ⟨n, hn.1⟩)) (h1 ⟨n, hn.1⟩))
  · rw [pick_none H, pick_none]
    rintro ⟨m, hm, hu⟩
    refine H ⟨(e.symm ⟨m, hm.1⟩).1, (hA _).2 (by simpa using hm), fun n hn => ?_⟩
    have h3 : e ⟨n, hn.1⟩ = ⟨m, hm.1⟩ := Subtype.ext (hu _ ((hA ⟨n, hn.1⟩).1 hn))
    rw [← h3]; simp

/-- The object at the level `q` of a chain. -/
def _root_.MoT.Sk15.Chain.pick (f : X → ℝ≥0∞) (q : ℝ≥0∞) : Chain X → Option (ℝ × X) := Quotient.lift (S15A4.pick f q) fun _ _ h => pick_same h

/-- Levels up to `L` are read from the record at `L`. -/
theorem pick_trunc (h : q ≤ L) : pick f q (rawTrunc f L r) = pick f q r := by
  have hA : ∀ n, At f q (rawTrunc f L r) n ↔ At f q r n := fun n => by
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (rawTrunc_some.1 h1).2
      rw [rawPre_trunc h3, entry_trunc h3] at h2
      exact ⟨(rawTrunc_some.1 h1).1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := h2.1.trans_le h
      exact ⟨rawTrunc_some.2 ⟨h1, h3⟩, by rwa [rawPre_trunc h3, entry_trunc h3]⟩
  by_cases H : ∃ n, At f q r n ∧ ∀ m, At f q r m → m = n
  · obtain ⟨n, hn, hu⟩ := H
    have h3 := hn.2.1.trans_le h
    rw [pick_eq hn hu, pick_eq ((hA n).2 hn) fun m hm => hu m ((hA m).1 hm), relab, relab, rawPre_trunc h3, rawTrunc_eq h3]
  · rw [pick_none H, pick_none]
    rintro ⟨n, hn, hu⟩
    exact H ⟨n, (hA n).1 hn, fun m hm => hu m ((hA m).2 hm)⟩

/-! ## Each object once -/

/-- Keep an entry of a list if no earlier entry has its label. -/
def canon (g : ℕ → Option (ℝ × X)) : RawChain X :=
  fun n => if ∃ k < n, (g k).isSome ∧ (g n).isSome ∧ lab g k = lab g n then none else g n

theorem canon_some {g : ℕ → Option (ℝ × X)} {n : ℕ} (h : (canon g n).isSome) :
    canon g n = g n ∧ ∀ k < n, (g k).isSome → lab g k ≠ lab g n := by
  unfold canon at h ⊢
  split_ifs at h ⊢ with H
  · simp at h
  · exact ⟨rfl, fun k hk h1 e => H ⟨k, hk, h1, h, e⟩⟩

/-- Chains which are determined by their sizes: different labels, positive finite sizes, finite prefixes. -/
structure Fine (f : X → ℝ≥0∞) (r : RawChain X) : Prop where
  labels : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j
  size : ∀ i, (r i).isSome → 0 < entry f r i ∧ entry f r i < ⊤
  pre : ∀ i, (r i).isSome → rawPre f r i < ⊤

theorem Fine.at_unique (h : Fine f r) {n m : ℕ} (hn : At f q r n) (hm : At f q r m) : n = m := by
  refine h.labels n m hn.1 hm.1 ?_
  rcases lt_trichotomy (lab r n) (lab r m) with hl | hl | hl
  · exact absurd (hn.2.2.trans_le (pre_add f hn.1 hl)) hm.2.1.not_gt
  · exact hl
  · exact absurd (hm.2.2.trans_le (pre_add f hm.1 hl)) hn.2.1.not_gt

theorem Fine.pre_lt_iff (h : Fine f r) {n m : ℕ} (hn : (r n).isSome) (hm : (r m).isSome) :
    (rawPre f r n).toReal < (rawPre f r m).toReal ↔ lab r n < lab r m := by
  rw [ENNReal.toReal_lt_toReal (h.pre n hn).ne (h.pre m hm).ne]
  refine ⟨fun hl => ?_, fun hl => (ENNReal.lt_add_right (h.pre n hn).ne (h.size n hn).1.ne').trans_le (pre_add f hn hl)⟩
  by_contra hc
  exact (rawPre_mono f r (not_lt.1 hc)).not_gt hl

/-- The levels at which the chain is read. -/
def level (j : ℕ) : ℝ≥0∞ := TopologicalSpace.denseSeq ℝ≥0∞ j

theorem Fine.exists_level (h : Fine f r) {n : ℕ} (hn : (r n).isSome) : ∃ j, At f (level j) r n := by
  have h1 : rawPre f r n < rawPre f r n + entry f r n := ENNReal.lt_add_right (h.pre n hn).ne (h.size n hn).1.ne'
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0∞).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1)
  exact ⟨j, hn, hj⟩

/-- **The labelled chain read along the levels is the chain.** -/
theorem Fine.canon_eq (h : Fine f r) : Chain.mk (canon fun j => pick f (level j) r) = Chain.mk r := by
  set g : ℕ → Option (ℝ × X) := fun j => pick f (level j) r with hg
  have hA : ∀ {j n} (hn : At f (level j) r n), g j = some ((rawPre f r n).toReal, ((r n).get hn.1).2) := fun {j n} hn => by
    rw [hg]; exact (pick_eq hn fun m hm => h.at_unique hm hn).trans (relab_eq f hn.1)
  have hB : ∀ j, (g j).isSome → ∃ n, At f (level j) r n := fun j hj => by
    by_contra hc
    have : g j = none := pick_none fun ⟨n, hn, _⟩ => hc ⟨n, hn⟩
    rw [this] at hj; simp at hj
  have hl : ∀ {j n}, At f (level j) r n → lab g j = (rawPre f r n).toReal := fun hn => by simp [lab, hA hn]
  have hC : ∀ n : {n // (canon g n).isSome}, ∃ i, At f (level n.1) r i := fun n => hB _ ((canon_some n.2).1 ▸ n.2)
  choose i hi using hC
  have inj : ∀ n m : {n // (canon g n).isSome}, i n = i m → ¬ n.1 < m.1 := fun n m e hlt => by
    refine (canon_some m.2).2 _ hlt (by rw [hA (hi n)]; rfl) ?_
    rw [hl (hi n), hl (hi m), e]
  let F : {n // (canon g n).isSome} → {n // (r n).isSome} := fun n => ⟨i n, (hi n).1⟩
  have hF : Function.Bijective F := by
    refine ⟨fun n m e => ?_, fun n => ?_⟩
    · have e' : i n = i m := congrArg Subtype.val e
      exact Subtype.ext (le_antisymm (not_lt.1 (inj m n e'.symm)) (not_lt.1 (inj n m e')))
    · have H := h.exists_level n.2
      have h1 := Nat.find_spec H
      have h2 : canon g (Nat.find H) = g (Nat.find H) := by
        unfold canon
        refine ite_eq_right ?_
        rintro ⟨k, hk, h3, -, h4⟩
        obtain ⟨m, hm⟩ := hB k h3
        rw [hl hm, hl h1] at h4
        have h5 : m = n.1 := h.labels m n.1 hm.1 n.2 (by
          rcases lt_trichotomy (lab r m) (lab r n.1) with h6 | h6 | h6
          · exact absurd ((h.pre_lt_iff hm.1 n.2).2 h6) (h4 ▸ lt_irrefl _)
          · exact h6
          · exact absurd ((h.pre_lt_iff n.2 hm.1).2 h6) (h4 ▸ lt_irrefl _))
        exact Nat.find_min H hk (h5 ▸ hm)
      refine ⟨⟨Nat.find H, by rw [h2, hA h1]; rfl⟩, Subtype.ext ?_⟩
      exact h.at_unique (hi _) h1
  have hv : ∀ n : {n // (canon g n).isSome}, (canon g n.1).get n.2 = ((rawPre f r (i n)).toReal, ((r (i n)).get (hi n).1).2) := fun n => by
    have := (canon_some n.2).1.trans (hA (hi n))
    simp only [this, Option.get_some]
  refine Quotient.sound ⟨Equiv.ofBijective F hF, fun n => ?_, fun n m => ?_⟩
  · rw [hv]; rfl
  · rw [hv, hv]
    show (rawPre f r (i n)).toReal < (rawPre f r (i m)).toReal ↔ ((r (i n)).get (hi n).1).1 < ((r (i m)).get (hi m).1).1
    rw [h.pre_lt_iff (hi n).1 (hi m).1, lab_eq (hi n).1, lab_eq (hi m).1]

end MoT.S15A4
