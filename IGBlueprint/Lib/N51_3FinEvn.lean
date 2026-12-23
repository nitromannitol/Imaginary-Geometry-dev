import IGBlueprint.Lib.N51_3FinTou

/-!
# Node 51.3: the events of the tree in the order of a tour

`Rd h`: a tour `(Z, v)` of the branches `B`. `Rd.mono`, `Rd.conv`: `v` increases along a branch, and the continuations of an event are on the same
side of the other events. `Grown P`: each proper beginning of `P` is a beginning of a branch. `Grown.inner`: such a curve is in the open
half-plane at times close to its end.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one part_run)
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono Ends)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)
open IGBlueprint.Lib.N51_1Fin.Tre (strict_part)

local notation "I" => unitInterval

/-- A tour of the branches. -/
structure Rd (S : Set Sph) (B : Sph → Curve) (e : BoundaryList) (Z : Curve) (v : Curve → ℝ) : Prop where
  tree : BTree S B
  hp : pole ∈ S
  dns : frontier half ⊆ closure S
  zero : pt 0 ∈ S → B (pt 0) = Curve.const (pt 0)
  he : range e = S
  tour : BoundaryTree.tours (fun n => B (e n)) e Z v

/-- An interior visit of a branch, given by its past. -/
def Evt (S : Set Sph) (B : Sph → Curve) (A : Curve) : Prop := A.finish ∈ half ∧ ∃ i : Lab S, A.Prefix (B i)

variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {v : Curve → ℝ}

theorem zero_not_half : pt 0 ∉ half := fun h => N7_3Fin.realPt_not_half 0 (by rw [N7_3Fin.realPt_zero]; exact h)

theorem Rd.events (h : Rd S B e Z v) {A : Curve} : A ∈ BoundaryTree.events (fun n => B (e n)) ↔ Evt S B A := by
  have heS : ∀ n, e n ∈ S := fun n => h.he ▸ mem_range_self n
  constructor
  · rintro ⟨hA, n, hn⟩
    refine ⟨hA, ⟨e n, heS n, fun e' => ?_⟩, hn⟩
    simp only [e'] at hn
    rw [h.zero (e' ▸ heS n)] at hn
    rw [prefix_const hn] at hA
    exact zero_not_half hA
  · rintro ⟨hA, i, hi⟩
    obtain ⟨n, hn⟩ : (i : Sph) ∈ range e := h.he ▸ i.2.1
    exact ⟨hA, n, by simp only [hn]; exact hi⟩

theorem Evt.ne {A : Curve} (h : Evt S B A) : A.finish ≠ pt 0 := fun e' => zero_not_half (e' ▸ h.1)

theorem Rd.val (h : Rd S B e Z v) {A : Curve} (hA : Evt S B A) : v A ∈ I ∧ Z.run (v A) = A.finish := h.tour.2.2.1 A (h.events.2 hA)

theorem Rd.iff (h : Rd S B e Z v) {A A' : Curve} (hA : Evt S B A) (hA' : Evt S B A') {i j : Lab S} (hi : A.Prefix (B i)) (hj : A'.Prefix (B j)) :
    v A < v A' ↔ (h.tree.twig h.hp).lt (i, Lc A) (j, Lc A') := by
  rw [← h.tour.2.2.2.2.2 A (h.events.2 hA) A' (h.events.2 hA')]
  exact h.tree.earlier_iff h.hp h.zero h.he hi hj hA.ne hA'.ne

theorem Rd.mono (h : Rd S B e Z v) {A A' : Curve} (hA : Evt S B A) (hA' : Evt S B A') (hs : A.StrictPrefix A') : v A < v A' :=
  (h.tour.2.2.2.2.2 A (h.events.2 hA) A' (h.events.2 hA')).1 (Or.inl hs)

theorem Rd.inj (h : Rd S B e Z v) {A A' : Curve} (hA : Evt S B A) (hA' : Evt S B A') (hs : v A = v A') : A = A' :=
  h.tour.2.2.2.2.1 (h.events.2 hA) (h.events.2 hA') hs

/-- **The continuations of an event** are on the same side of an event which is not a continuation. -/
theorem Rd.conv (h : Rd S B e Z v) {A A' C : Curve} (hA : Evt S B A) (hA' : Evt S B A') (hC : Evt S B C) (hp : A.Prefix A') (hn : ¬ A.Prefix C) :
    v A < v C ↔ v A' < v C := by
  have hA1 := hA'
  have hC1 := hC
  obtain ⟨-, i, hi⟩ := hA'
  obtain ⟨-, j, hj⟩ := hC
  have hAi := prefix_trans hp hi
  have hl := len_le hp
  have hκ := h.tree.com_le i j
  have hn' : ¬ (Lc A ≤ com B i j ∧ Lc A ≤ Lc C) := fun ⟨h1, h2⟩ => hn (by
    rw [eq_bg (h.tree.len' i) hAi, h.tree.com_eq (Lc_nonneg A) h1, eq_bg (h.tree.len' j) hj]
    exact bg_mono (h.tree.len' j) (Lc_nonneg A) h2 (len_le hj))
  rw [h.iff hA hC1 hAi hj, h.iff hA1 hC1 hi hj]
  show ((Lc A ≤ com B i j ∨ Lc C ≤ com B i j) ∧ Lc A < Lc C ∨ com B i j < Lc A ∧ com B i j < Lc C ∧ _) ↔
    ((Lc A' ≤ com B i j ∨ Lc C ≤ com B i j) ∧ Lc A' < Lc C ∨ com B i j < Lc A' ∧ com B i j < Lc C ∧ _)
  rcases le_or_gt (Lc A) (com B i j) with h1 | h1
  · have h2 : Lc C < Lc A := by by_contra! h3; exact hn' ⟨h1, h3⟩
    constructor
    · rintro (h3 | h3) <;> linarith [h3.1, h3.2]
    · rintro (h3 | h3)
      · linarith [h3.2]
      · linarith [h3.2.1]
  · have h1' := h1.trans_le hl
    constructor
    · rintro (⟨h3 | h3, h4⟩ | h3)
      · linarith
      · linarith
      · exact Or.inr ⟨h1', h3.2⟩
    · rintro (⟨h3 | h3, h4⟩ | h3)
      · linarith
      · linarith
      · exact Or.inr ⟨h1, h3.2⟩

/-! ### Curves which grow along the branches -/

/-- Each proper beginning is a beginning of a branch. -/
def Grown (S : Set Sph) (B : Sph → Curve) (P : Curve) : Prop := 0 < Lc P ∧ ∀ t ∈ Ico (0:ℝ) 1, ∃ i : Lab S, (P.part 0 t).Prefix (B i)

theorem part_fin (P : Curve) {t : ℝ} (ht : t ∈ I) : (P.part 0 t).finish = P.run t := by
  have := part_run P ht (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at this; exact this

/-- Points of a common beginning. -/
theorem run_common {P c : Curve} (hc : 0 < Lc c) {t : ℝ} (ht : t ∈ I) (h : (P.part 0 t).Prefix c) : P.run t = c.run (t * Lc P / Lc c) := by
  have h1 := congrArg Curve.finish (eq_bg hc h)
  have h2 := len_le h
  rw [part_fin P ht, bg_finish hc (Lc_nonneg _) h2, Lc_part P ht] at h1
  exact h1

theorem Grown.inner {P : Curve} (hP : Grown S B P) (h : BTree S B) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : ∃ u ∈ Ioo t 1, P.run u ∈ half := by
  have ht' : (t + 1) / 2 ∈ Ico (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨i, hi⟩ := hP.2 _ ht'
  have hL := h.len' i
  have hc := len_le hi
  rw [Lc_part P ⟨ht'.1, ht'.2.le⟩] at hc
  have hlt : t * Lc P < (t + 1) / 2 * Lc P := mul_lt_mul_of_pos_right (by linarith [ht.2]) hP.1
  obtain ⟨r, hr, hr', -⟩ := h.fresh i i.2.1 i.2.2 (t * Lc P / Lc (B i)) ((t + 1) / 2 * Lc P / Lc (B i)) (div_nonneg (mul_nonneg ht.1 hP.1.le) hL.le)
    (div_lt_div_of_pos_right hlt hL) ((div_le_one hL).2 hc)
  have r1 := (div_lt_iff₀ hL).1 hr.1
  have r2 := (lt_div_iff₀ hL).1 hr.2
  have u1 : t < r * Lc (B i) / Lc P := (lt_div_iff₀ hP.1).2 r1
  have u2 : r * Lc (B i) / Lc P < (t + 1) / 2 := (div_lt_iff₀ hP.1).2 r2
  have uI : r * Lc (B i) / Lc P ∈ I := ⟨ht.1.trans u1.le, by linarith [ht.2]⟩
  refine ⟨_, ⟨u1, by linarith [ht.2]⟩, ?_⟩
  rw [run_common hL uI (prefix_trans (prefix_part uI ⟨ht'.1, ht'.2.le⟩ u2.le) hi), div_mul_cancel₀ _ hP.1.ne', mul_div_cancel_right₀ _ hL.ne']
  exact hr'

theorem Grown.evt {P : Curve} (hP : Grown S B P) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (h : P.run u ∈ half) : Evt S B (P.part 0 u) :=
  ⟨by rw [part_fin P ⟨hu.1, hu.2.le⟩]; exact h, hP.2 u hu⟩

theorem part_lt {P : Curve} (hP : 0 < Lc P) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : (P.part 0 s).StrictPrefix (P.part 0 t) :=
  (strict_len hP (prefix_self_part ⟨hs, hst.le.trans ht⟩) (prefix_self_part ⟨hs.trans hst.le, ht⟩)).2 (by
    rw [Lc_part P ⟨hs, hst.le.trans ht⟩, Lc_part P ⟨hs.trans hst.le, ht⟩]; exact mul_lt_mul_of_pos_right hst hP)

/-- A proper beginning is a proper piece. -/
theorem strict_piece {A P : Curve} (h : A.StrictPrefix P) : ∃ u ∈ Ico (0:ℝ) 1, A = P.part 0 u := by
  obtain ⟨⟨u, hu, rfl⟩, h2⟩ := h
  exact ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun e' => h2 (by rw [e', part_zero_one])⟩, rfl⟩

end IGBlueprint.Lib.N51_3Fin
