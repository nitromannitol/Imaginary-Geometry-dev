import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Node 51.3: the order of the tour (combinatorics)

`Twig`: the lengths, the common lengths and the boundary coordinates of a family of branches. The coordinate of the closing is `0`; two
branches separate at a boundary point strictly between their targets (`fork`). `lt` is the order of the tour: a point comes before the points
after it on its branch, and at a separation the side away from the closing comes first. It is a strict linear order of the points
(`lt_trans`, `lt_total`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

/-- The numbers of a tree of branches. `L i` is the length of the branch `i`, `κ i j` the common length of two branches, `s i` the
coordinate of the target (`0` is the closing), `X i ℓ` the coordinate of the point at the length `ℓ`. -/
structure Twig (ι : Type*) where
  L : ι → ℝ
  κ : ι → ι → ℝ
  s : ι → ℝ
  X : ι → ℝ → ℝ
  symm : ∀ i j, κ i j = κ j i
  self : ∀ i, κ i i = L i
  le : ∀ i j, κ i j ≤ L i
  pos : ∀ i j, 0 < κ i j
  ultra : ∀ i j k c, c ≤ κ i j → c ≤ κ j k → c ≤ κ i k
  congr : ∀ i j ℓ, ℓ ≤ κ i j → X i ℓ = X j ℓ
  ends : ∀ i, X i (L i) = s i
  sep : ∀ i j, i ≠ j → s i ≠ s j
  fork : ∀ i j, κ i j < L i → κ i j < L j → X i (κ i j) ≠ 0 ∧
    (s i < X i (κ i j) ∧ X i (κ i j) < s j ∨ s j < X i (κ i j) ∧ X i (κ i j) < s i)
  arc : ∀ i j q, κ i j < L i → κ i j < L j → (X i (κ i j) < s q ∧ s q < s i ∨ s i < s q ∧ s q < X i (κ i j)) → κ i j < κ i q
  miss : ∀ i j, i ≠ j → κ i j = L i → (s j < 0 → s i < s j ∨ 0 < s i) ∧ (0 < s j → s j < s i ∨ s i < 0)

namespace Twig

variable {ι : Type*} (T : Twig ι)

theorem le' (i j : ι) : T.κ i j ≤ T.L j := T.symm i j ▸ T.le j i

/-- Two of the three common lengths agree, and the third one is not smaller. -/
theorem iso {i j k : ι} (h : T.κ i j < T.κ j k) : T.κ i k = T.κ i j := by
  refine le_antisymm ?_ (T.ultra i j k _ le_rfl h.le)
  by_contra! h'
  exact absurd (T.ultra i k j (min (T.κ i k) (T.κ j k)) (min_le_left _ _) (by rw [T.symm k j]; exact min_le_right _ _)) (not_le.2 (lt_min h' h))

/-- The branches `i` and `j` separate before their ends. -/
def Fk (i j : ι) : Prop := T.κ i j < T.L i ∧ T.κ i j < T.L j

/-- At the separation of `i` and `j` the branch `j` is on the side of the closing. -/
def Fst (i j : ι) : Prop := let x := T.X i (T.κ i j)
  T.Fk i j ∧ (x < 0 ∧ s T i < x ∧ x < s T j ∨ 0 < x ∧ s T j < x ∧ x < s T i)

theorem Fk.symm {T : Twig ι} {i j : ι} (h : T.Fk i j) : T.Fk j i := by
  unfold Fk at *; rw [T.symm j i]; exact ⟨h.2, h.1⟩

theorem X_symm (i j : ι) : T.X j (T.κ j i) = T.X i (T.κ i j) := by
  rw [T.symm j i]; exact (T.congr i j _ le_rfl).symm

theorem fst_or {i j : ι} (h : T.Fk i j) : T.Fst i j ∨ T.Fst j i := by
  obtain ⟨h0, h1⟩ := T.fork i j h.1 h.2
  unfold Fst
  simp only [T.X_symm i j]
  rcases lt_or_gt_of_ne h0 with h2 | h2 <;> rcases h1 with h1 | h1
  · exact Or.inl ⟨h, Or.inl ⟨h2, h1⟩⟩
  · exact Or.inr ⟨h.symm, Or.inl ⟨h2, h1⟩⟩
  · exact Or.inr ⟨h.symm, Or.inr ⟨h2, h1⟩⟩
  · exact Or.inl ⟨h, Or.inr ⟨h2, h1⟩⟩

theorem fst_asymm {i j : ι} (h : T.Fst i j) (h' : T.Fst j i) : False := by
  unfold Fst at h h'
  simp only [T.X_symm i j] at h'
  obtain ⟨-, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  rcases h with h | h <;> rcases h' with h' | h' <;> linarith [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]

/-- **The direction depends only on the germ** of the second branch. -/
theorem fst_right {i j k : ι} (h : T.κ i j < T.κ j k) : T.Fst i j ↔ T.Fst i k := by
  have e := T.iso h
  have a1 := T.le' j k
  have a2 := T.le j k
  constructor
  · rintro ⟨h1, h2⟩
    have hf : T.Fk i k := ⟨by rw [e]; exact h1.1, by rw [e]; linarith⟩
    obtain ⟨-, h3⟩ := T.fork i k hf.1 hf.2
    refine ⟨hf, ?_⟩
    rw [e] at h3 ⊢
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact Or.inl ⟨h2.1, h3⟩
    · linarith [h2.2.1, h3.2]
    · linarith [h2.2.2, h3.1]
    · exact Or.inr ⟨h2.1, h3⟩
  · rintro ⟨h1, h2⟩
    have hf : T.Fk i j := ⟨by rw [← e]; exact h1.1, by linarith⟩
    obtain ⟨-, h3⟩ := T.fork i j hf.1 hf.2
    refine ⟨hf, ?_⟩
    rw [e] at h2
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact Or.inl ⟨h2.1, h3⟩
    · linarith [h2.2.1, h3.2]
    · linarith [h2.2.2, h3.1]
    · exact Or.inr ⟨h2.1, h3⟩

theorem fst_left {i j k : ι} (h : T.κ i j < T.κ i k) : T.Fst i j ↔ T.Fst k j := by
  have h' : T.κ j i < T.κ i k := by rwa [T.symm j i]
  have e1 := T.fst_right h'
  have e := T.iso h'
  have hk : T.Fk i j ↔ T.Fk k j := by
    have a := T.le i k
    have b := T.le' i k
    have c := T.le' i j
    have e2 : T.κ k j = T.κ i j := by rw [T.symm k j, e, T.symm]
    unfold Fk
    rw [e2]
    constructor
    · rintro ⟨-, h2⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨-, h2⟩; exact ⟨by linarith, h2⟩
  constructor
  · intro h1
    rcases T.fst_or (hk.1 h1.1) with h2 | h2
    · exact h2
    · exact (T.fst_asymm h1 (e1.2 h2)).elim
  · intro h1
    rcases T.fst_or (hk.2 h1.1) with h2 | h2
    · exact h2
    · exact (T.fst_asymm h1 (e1.1 h2)).elim

/-- **Only two directions**: two branches on the same side of a third one at one length go on together. -/
theorem two_left {i j k : ι} (h1 : T.Fst i k) (h2 : T.Fst j k) (h : T.κ i k = T.κ j k) : T.κ i k < T.κ i j := by
  have h3 : T.κ i k ≤ T.κ i j := T.ultra i k j _ le_rfl (by rw [T.symm k j, h])
  refine lt_of_le_of_ne h3 fun e => ?_
  have x1 : T.X i (T.κ i j) = T.X i (T.κ i k) := by rw [e]
  have x2 : T.X j (T.κ j k) = T.X i (T.κ i k) := by
    rw [← h]; exact (T.congr i j _ h3).symm
  obtain ⟨-, h4⟩ := T.fork i j (e ▸ h1.1.1) (by rw [← e, h]; exact h2.1.1)
  have g1 := h1.2
  have g2 := h2.2
  simp only [x2] at g2
  rw [x1] at h4
  rcases h4 with h4 | h4 <;> rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;>
    linarith [h4.1, h4.2, g1.1, g1.2.1, g1.2.2, g2.1, g2.2.1, g2.2.2]

theorem two_right {i j k : ι} (h1 : T.Fst k i) (h2 : T.Fst k j) (h : T.κ k i = T.κ k j) : T.κ k i < T.κ i j := by
  have h3 : T.κ k i ≤ T.κ i j := T.ultra i k j _ (by rw [T.symm i k]) h.le
  refine lt_of_le_of_ne h3 fun e => ?_
  have x1 : T.X i (T.κ i j) = T.X k (T.κ k i) := by rw [← e]; exact (T.congr k i _ le_rfl).symm
  have x2 : T.X k (T.κ k j) = T.X k (T.κ k i) := by rw [h]
  obtain ⟨-, h4⟩ := T.fork i j (e ▸ h1.1.2) (by rw [← e, h]; exact h2.1.2)
  have g1 := h1.2
  have g2 := h2.2
  simp only [x2] at g2
  rw [x1] at h4
  rcases h4 with h4 | h4 <;> rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;>
    linarith [h4.1, h4.2, g1.1, g1.2.1, g1.2.2, g2.1, g2.2.1, g2.2.2]

theorem no_chain {i j k : ι} (h1 : T.Fst i j) (h2 : T.Fst j k) (h : T.κ i j = T.κ j k) : False := by
  have x2 : T.X j (T.κ j k) = T.X i (T.κ i j) := by rw [← h]; exact (T.congr i j _ le_rfl).symm
  have g1 := h1.2
  have g2 := h2.2
  simp only [x2] at g2
  rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> linarith [g1.1, g1.2.1, g1.2.2, g2.1, g2.2.1, g2.2.2]

/-! ### The order -/

/-- The points of the tree. -/
def Pt : Set (ι × ℝ) := {A | 0 ≤ A.2 ∧ A.2 ≤ T.L A.1}

/-- **The order of the tour.** -/
def lt (A B : ι × ℝ) : Prop :=
  (A.2 ≤ T.κ A.1 B.1 ∨ B.2 ≤ T.κ A.1 B.1) ∧ A.2 < B.2 ∨ T.κ A.1 B.1 < A.2 ∧ T.κ A.1 B.1 < B.2 ∧ T.Fst A.1 B.1

theorem lt_same {i : ι} {a b : ℝ} (ha : a ≤ T.L i) : T.lt (i, a) (i, b) ↔ a < b := by
  unfold lt
  simp only [T.self]
  constructor
  · rintro (h | h)
    · exact h.2
    · linarith [h.1]
  · exact fun h => Or.inl ⟨Or.inl ha, h⟩

theorem lt_asymm {A B : ι × ℝ} (h : T.lt A B) (h' : T.lt B A) : False := by
  unfold lt at h h'
  rw [T.symm B.1 A.1] at h'
  rcases h with h | h <;> rcases h' with h' | h'
  · linarith [h.2, h'.2]
  · rcases h.1 with h1 | h1 <;> linarith [h'.1, h'.2.1]
  · rcases h'.1 with h1 | h1 <;> linarith [h.1, h.2.1]
  · exact T.fst_asymm h.2.2 h'.2.2

theorem lt_irrefl (A : ι × ℝ) : ¬ T.lt A A := fun h => T.lt_asymm h h

/-- The two names denote one point. -/
def Same (A B : ι × ℝ) : Prop := A.2 = B.2 ∧ A.2 ≤ T.κ A.1 B.1

theorem lt_total {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) : T.lt A B ∨ T.Same A B ∨ T.lt B A := by
  unfold lt Same
  rw [T.symm B.1 A.1]
  by_cases h : A.2 ≤ T.κ A.1 B.1 ∨ B.2 ≤ T.κ A.1 B.1
  · rcases lt_trichotomy A.2 B.2 with h1 | h1 | h1
    · exact Or.inl (Or.inl ⟨h, h1⟩)
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      rcases h with h | h
      · exact h
      · rw [h1]; exact h
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm, h1⟩))
  · push Not at h
    rcases T.fst_or ⟨h.1.trans_le hA.2, h.2.trans_le hB.2⟩ with h1 | h1
    · exact Or.inl (Or.inr ⟨h.1, h.2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1, h1⟩))

theorem lt_trans {A B C : ι × ℝ} (h1 : T.lt A B) (h2 : T.lt B C) : T.lt A C := by
  obtain ⟨i, a⟩ := A; obtain ⟨j, b⟩ := B; obtain ⟨k, c⟩ := C
  unfold lt at *
  simp only at *
  have u1 := T.ultra i j k
  have u2 := T.ultra j i k
  have u3 := T.ultra i k j
  rw [T.symm j i] at u2
  rw [T.symm k j] at u3
  rcases lt_trichotomy (T.κ i j) (T.κ j k) with hc | hc | hc
  · have e := T.iso hc
    rw [e, ← T.fst_right hc]
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1', h1''⟩
    · have ha : a ≤ T.κ i j := by rcases h1 with h | h <;> linarith
      refine Or.inl ⟨Or.inl ha, ?_⟩
      rcases h2 with ⟨-, h2⟩ | ⟨h2, h2', -⟩ <;> linarith
    · refine Or.inr ⟨h1, ?_, h1''⟩
      rcases h2 with ⟨-, h2⟩ | ⟨h2, h2', -⟩ <;> linarith
  · rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1', h1''⟩
    · have ha : a ≤ T.κ i j := by rcases h1 with h | h <;> linarith
      refine Or.inl ⟨Or.inl (u1 a ha (by linarith)), ?_⟩
      rcases h2 with ⟨-, h2⟩ | ⟨h2, h2', -⟩ <;> linarith
    · rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2', h2''⟩
      · rcases h2 with h2 | h2 <;> linarith
      · exact (T.no_chain h1'' h2'' hc).elim
  · have e : T.κ i k = T.κ j k := by
      have := T.iso (i := k) (j := j) (k := i) (by rw [T.symm k j, T.symm j i]; exact hc)
      rw [T.symm i k, this, T.symm]
    rw [e, T.fst_left (i := i) (j := k) (k := j) (by rw [e]; exact hc)]
    rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2', h2''⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rcases h1 with ⟨-, h1⟩ | ⟨h1, h1', -⟩
        · rcases h2 with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr h
        · rcases h2 with h | h
          · linarith
          · exact Or.inr h
      · rcases h1 with ⟨-, h1⟩ | ⟨h1, h1', -⟩
        · linarith
        · rcases h2 with h | h <;> linarith
    · rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1', h1''⟩
      · by_cases ha : a ≤ T.κ j k
        · exact Or.inl ⟨Or.inl ha, by linarith⟩
        · push Not at ha
          exact Or.inr ⟨ha, h2', h2''⟩
      · exact Or.inr ⟨by linarith, h2', h2''⟩

end Twig
end IGBlueprint.Lib.N51_3Fin
