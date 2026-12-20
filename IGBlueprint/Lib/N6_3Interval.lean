import IGBlueprint.Lib.N6_3Pair
import IGBlueprint.Lib.N15_1Early

/-!
# Node 6.3: the interval comparison, one move at a time

IG.tex 1953-1962: "Changing readings on compact intervals away from the ends preserves the
measure class on paths missing those closed intervals [...] subdivide into pieces in the inner
quarters of balls [...] Change one piece at a time [...] Thus Lemma (shiftmarks) applies
successively." This file provides the single move on the left side:

* `moveL w x x'`: every left entry at the position `x` moved to `x'`;
* `cum_moveL_left`, `cum_moveL_right`, `ordered_moveL`, `ready_moveL`, `mem_marks_moveL`: the
  cumulatives change only between `|x|` and `|x'|`, and order and readiness are kept when no
  other left mark lies strictly between `x'` and `x`;
* `moveL_self`, `moveL_moveL`: moves compose;
* `comparison_moveL`: the box comparison of node 6.1 for one move, with the box of center
  `(x + x') / 2`, radius `2 (x - x')` and `δ = 1/4`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3Interval
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair

/-- Move every left entry at the position `x` to the position `x'`. -/
def moveL (w : Word) (x x' : ℝ) : Word :=
  ⟨w.left.map fun e => (if e.1 = x then x' else e.1, e.2), w.right⟩

theorem atSide_left (w : Word) : w.atSide .left = w.left := by
  simp [Word.atSide, Side.select]

theorem atSide_right (w : Word) : w.atSide .right = w.right := by
  simp [Word.atSide, Side.select]

theorem cum_moveL_right (w : Word) (x x' r : ℝ) :
    (moveL w x x').cum .right r = w.cum .right r := by
  rw [cum_eq, cum_eq, atSide_right, atSide_right]
  rfl

theorem cum_moveL_left (w : Word) {x x' r : ℝ} (h : |x| ≤ r ↔ |x'| ≤ r) :
    (moveL w x x').cum .left r = w.cum .left r := by
  rw [cum_eq, cum_eq, atSide_left, atSide_left]
  show ((w.left.map _).map _).sum = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  dsimp only [Function.comp_apply]
  by_cases he : e.1 = x
  · rw [ite_eq_left he, he]
    exact if_congr h.symm rfl rfl
  · rw [ite_eq_right he]

theorem mem_range_xL {w : Word} {x : ℝ} : x ∈ range w.xL ↔ ∃ b, (x, b) ∈ w.left := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(w.left.get i).2, List.get_mem w.left i⟩
  · rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
    exact ⟨i, show (w.left.get i).1 = x by rw [hi]⟩

theorem antitone_xL_iff {w : Word} :
    Antitone w.xL ↔ w.left.Pairwise (fun e f => f.1 ≤ e.1) := by
  constructor
  · intro h
    exact List.pairwise_iff_getElem.2 fun i j hi hj hij =>
      h (Fin.mk_le_mk.2 hij.le : (⟨i, hi⟩ : Fin w.left.length) ≤ ⟨j, hj⟩)
  · intro h i j hij
    rcases hij.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 h i.1 j.1 i.2 j.2 hlt
    · rw [heq]

theorem nonpos_xL_iff {w : Word} : (∀ i, w.xL i ≤ 0) ↔ ∀ e ∈ w.left, e.1 ≤ 0 := by
  constructor
  · intro h e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
    exact h i
  · intro h i
    exact h _ (List.get_mem w.left i)

/-- **A move inside a gap keeps the word ordered.** -/
theorem ordered_moveL {w : Word} (hw : w.ordered) {x x' : ℝ} (hx' : x' ≤ 0) (hxx : x' ≤ x)
    (hgap : ∀ e ∈ w.left, e.1 ≤ x' ∨ x ≤ e.1) : (moveL w x x').ordered := by
  obtain ⟨hL1, hL2, hR1, hR2⟩ := hw
  refine ⟨?_, ?_, hR1, hR2⟩
  · rw [antitone_xL_iff] at hL1 ⊢
    show (w.left.map _).Pairwise _
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hL1
    intro e f he hf hfe
    show (if f.1 = x then x' else f.1) ≤ (if e.1 = x then x' else e.1)
    by_cases hf' : f.1 = x <;> by_cases he' : e.1 = x
    · rw [ite_eq_left hf', ite_eq_left he']
    · rw [ite_eq_left hf', ite_eq_right he']
      rw [hf'] at hfe
      exact le_trans hxx hfe
    · rw [ite_eq_right hf', ite_eq_left he']
      rw [he'] at hfe
      rcases hgap f hf with h | h
      · exact h
      · exact absurd (le_antisymm hfe h) hf'
    · rw [ite_eq_right hf', ite_eq_right he']
      exact hfe
  · rw [nonpos_xL_iff] at hL2 ⊢
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    show (if f.1 = x then x' else f.1) ≤ 0
    by_cases hf' : f.1 = x
    · rw [ite_eq_left hf']
      exact hx'
    · rw [ite_eq_right hf']
      exact hL2 f hf

/-- **A move inside a gap away from `0` keeps the word ready**: the cumulatives at `0` do not
change. -/
theorem ready_moveL {w : Word} (hw : w.ready) {x x' : ℝ} (hx : x < 0) (hx' : x' < 0)
    (hxx : x' ≤ x) (hgap : ∀ e ∈ w.left, e.1 ≤ x' ∨ x ≤ e.1) : (moveL w x x').ready := by
  refine ⟨ordered_moveL hw.1 hx'.le hxx hgap, fun h => hw.2 ?_⟩
  rw [N15_1.threshold_iff_cum] at h ⊢
  have h0 : |x| ≤ 0 ↔ |x'| ≤ 0 :=
    ⟨fun h' => absurd (abs_nonpos_iff.1 h') hx.ne, fun h' => absurd (abs_nonpos_iff.1 h') hx'.ne⟩
  rwa [cum_moveL_left w h0, cum_moveL_right] at h

theorem mem_marks_moveL {w : Word} {x x' t : ℝ} (ht : t ∈ (moveL w x x').marks) :
    t ∈ w.marks ∨ t = x' := by
  rcases mem_marks.1 ht with h | h | h
  · exact Or.inl (mem_marks.2 (Or.inl h))
  · obtain ⟨b, hb⟩ := mem_range_xL.1 h
    obtain ⟨e, he, heq⟩ := List.mem_map.1 hb
    by_cases hex : e.1 = x
    · rw [ite_eq_left hex] at heq
      exact Or.inr (Prod.mk.inj heq).1.symm
    · rw [ite_eq_right hex] at heq
      refine Or.inl (mem_marks.2 (Or.inr (Or.inl (mem_range_xL.2 ⟨e.2, ?_⟩))))
      rw [← (Prod.mk.inj heq).1]
      exact he
  · exact Or.inl (mem_marks.2 (Or.inr (Or.inr h)))

theorem moveL_self (w : Word) (x : ℝ) : moveL w x x = w := by
  have h : (fun e : ℝ × ℝ => (if e.1 = x then x else e.1, e.2)) = id := by
    funext e
    by_cases he : e.1 = x
    · rw [ite_eq_left he, ← he]
      rfl
    · rw [ite_eq_right he]
      rfl
  show (⟨w.left.map _, w.right⟩ : Word) = w
  rw [h, List.map_id]

/-- **Moves compose** when the intermediate position carries no original left entry. -/
theorem moveL_moveL (w : Word) {x a b : ℝ} (ha : a = x ∨ ∀ e ∈ w.left, e.1 ≠ a) :
    moveL (moveL w x a) a b = moveL w x b := by
  rcases ha with rfl | ha
  · rw [moveL_self]
  · show (⟨(w.left.map _).map _, w.right⟩ : Word) = ⟨w.left.map _, w.right⟩
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    dsimp only [Function.comp_apply]
    by_cases hex : e.1 = x
    · rw [ite_eq_left hex, ite_eq_left (rfl : a = a), ite_eq_left hex]
    · rw [ite_eq_right hex, ite_eq_right (ha e he), ite_eq_right hex]

theorem valid_oneBox' {c r : ℝ} (hr : 0 < r) (hrc : r < |c|) : (oneBox c r).valid := by
  refine ⟨fun i => ⟨hr, hrc⟩, fun i j hij => absurd (Fin.ext ?_) hij⟩
  have h1 := i.2
  have h2 := j.2
  simp only [oneBox] at h1 h2
  omega

/-- **The box comparison of node 6.1 for one move** of the left entries at `x` to `x' < x`,
when no other left mark lies strictly between them and every mark in the box lies between
them. -/
theorem comparison_moveL {w : Word} (hw : w.ready) {x x' : ℝ} (hxx : x' < x) (hx : x < 0)
    (hval : 2 * (x - x') < |(x + x') / 2|)
    (hgap : ∀ e ∈ w.left, e.1 ≤ x' ∨ x ≤ e.1)
    (hin : ∀ t ∈ w.marks, |t - (x + x') / 2| ≤ 2 * (x - x') → x' ≤ t ∧ t ≤ x) :
    (oneBox ((x + x') / 2) (2 * (x - x'))).comparison w (moveL w x x') (1/4) := by
  have hρ0 : 0 < 2 * (x - x') := by linarith
  have hx' : x' < 0 := hxx.trans hx
  have hconf : ∀ t, x' ≤ t → t ≤ x → |t - (x + x') / 2| ≤ 1/4 * (2 * (x - x')) :=
    fun t h1 h2 => by
      rw [abs_le]
      constructor <;> linarith
  refine ⟨valid_oneBox' hρ0 hval, by norm_num, le_rfl, hw, ready_moveL hw hx hx' hxx.le hgap,
    ?_, ?_, ?_, ?_⟩
  · intro t ht i h
    obtain ⟨h1, h2⟩ := hin t ht h
    exact hconf t h1 h2
  · intro t ht i h
    rcases mem_marks_moveL ht with ht' | rfl
    · obtain ⟨h1, h2⟩ := hin t ht' h
      exact hconf t h1 h2
    · exact hconf _ le_rfl hxx.le
  · intro s
    cases s
    · exact (cum_moveL_left w ⟨fun h => absurd (abs_nonpos_iff.1 h) hx.ne,
        fun h => absurd (abs_nonpos_iff.1 h) hx'.ne⟩).symm
    · exact (cum_moveL_right w x x' 0).symm
  · intro s t ht htU
    cases s
    · have ht0 : t < 0 := by
        have h1 : 0 < Side.left.sign * t := ht
        simp only [Side.sign, neg_mul, one_mul, neg_pos] at h1
        exact h1
      have hout : 2 * (x - x') < |t - (x + x') / 2| :=
        lt_of_not_ge fun h => htU (realPt_mem_union.2 h)
      refine (cum_moveL_left w ?_).symm
      rw [abs_of_neg ht0, abs_of_neg hx, abs_of_neg hx']
      rcases lt_abs.1 hout with h | h
      · constructor <;> intro h' <;> exfalso <;> linarith
      · constructor <;> intro _ <;> linarith
    · exact (cum_moveL_right w x x' _).symm

/-! ### Marching a block of marks to the next mark -/

/-- The closed `ε`-neighbourhood, in the closed half plane, of the real segment `[a, b]`. -/
def Strip (a b ε : ℝ) : Region :=
  {p ∈ closure half | p ≠ pole ∧ ∃ t ∈ Icc a b, ‖value p - (t : ℂ)‖ ≤ ε}

/-- The curves whose trace misses the region `N`. -/
def MissS (N : Region) : Set Curve := {c | Disjoint c.trace N}

theorem union_subset_strip {a b c ρ ε : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hρ : ρ ≤ ε) :
    (oneBox c ρ).union ⊆ Strip a b ε :=
  fun _ ⟨hp, hne, _, hi⟩ => ⟨hp, hne, c, ⟨hac, hcb⟩, hi.trans hρ⟩

theorem missS_subset {L : Boxes} {N : Region} (h : L.union ⊆ N) : MissS N ⊆ Miss L :=
  fun _ hc => Disjoint.mono_right h hc

theorem equiv_refl {X : Type} [MeasurableSpace X] (μ : Measure X) : Equivalent μ μ :=
  ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

theorem equiv_trans {X : Type} [MeasurableSpace X] {μ ν ρ : Measure X} (h1 : Equivalent μ ν)
    (h2 : Equivalent ν ρ) : Equivalent μ ρ :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem equiv_restrict_mono {X : Type} [MeasurableSpace X] {μ ν : Measure X} {S T : Set X}
    (hST : S ⊆ T) (h : Equivalent (μ.restrict T) (ν.restrict T)) :
    Equivalent (μ.restrict S) (ν.restrict S) :=
  ⟨ac_restrict_mono hST h.1, ac_restrict_mono hST h.2⟩

/-- The marks after a move: the new position, or an old mark other than the moved one. -/
theorem mem_marks_moveL' {w : Word} (hw : w.ordered) {x a t : ℝ} (hx : x < 0)
    (ht : t ∈ (moveL w x a).marks) : t = a ∨ (t ∈ w.marks ∧ t ≠ x) := by
  by_cases hax : a = x
  · rw [hax, moveL_self] at ht
    by_cases hta : t = a
    · exact Or.inl hta
    · exact Or.inr ⟨ht, fun h => hta (h.trans hax.symm)⟩
  · rcases mem_marks.1 ht with h | h | h
    · refine Or.inr ⟨mem_marks.2 (Or.inl h), ?_⟩
      rw [h]
      exact hx.ne'
    · obtain ⟨b, hb⟩ := mem_range_xL.1 h
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hb
      by_cases hex : e.1 = x
      · rw [ite_eq_left hex] at heq
        exact Or.inl (Prod.mk.inj heq).1.symm
      · rw [ite_eq_right hex] at heq
        have h1 := (Prod.mk.inj heq).1
        refine Or.inr ⟨mem_marks.2 (Or.inr (Or.inl (mem_range_xL.2 ⟨e.2, ?_⟩))), ?_⟩
        · rw [← h1]
          exact he
        · rw [← h1]
          exact hex
    · refine Or.inr ⟨mem_marks.2 (Or.inr (Or.inr h)), ?_⟩
      obtain ⟨i, rfl⟩ := h
      exact ne_of_gt (lt_of_lt_of_le hx (hw.2.2.2 i))

/-- The left entries after a move: at the new position, or an old entry not at the moved one. -/
theorem mem_left_moveL {w : Word} {x a : ℝ} {e : ℝ × ℝ} (he : e ∈ (moveL w x a).left) :
    e.1 = a ∨ (e.1 ∈ w.marks ∧ e.1 ≠ x) := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
  by_cases hfx : f.1 = x
  · left
    show (if f.1 = x then a else f.1) = a
    rw [ite_eq_left hfx]
  · right
    show (if f.1 = x then a else f.1) ∈ w.marks ∧ (if f.1 = x then a else f.1) ≠ x
    rw [ite_eq_right hfx]
    exact ⟨mem_marks.2 (Or.inr (Or.inl (mem_range_xL.2 ⟨f.2, hf⟩))), hfx⟩

theorem mem_marks_of_left {w : Word} {e : ℝ × ℝ} (he : e ∈ w.left) : e.1 ∈ w.marks :=
  mem_marks.2 (Or.inr (Or.inl (mem_range_xL.2 ⟨e.2, he⟩)))

/-- **Marching a block of left marks to the next mark** keeps the chord law up to equivalence on
curves missing the strip over the gap. The block at `x` moves to `z < x` across a gap without
marks, in steps `h` and a last step `2 h`, each a box comparison of node 6.1. -/
theorem equiv_march {k : ℝ}
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.ready) {x z ε g : ℝ} (hzx : z < x) (hx : x < 0) (hε : 0 < ε)
    (hg : 0 < g) (hmk : ∀ t ∈ w.marks, t ≤ z ∨ x ≤ t)
    (hlo : ∀ t ∈ w.marks, t < z → t < z - g) (hhi : ∀ t ∈ w.marks, x < t → x + g < t) :
    Equivalent ((chordal k w).restrict (MissS (Strip z x ε)))
      ((chordal k (moveL w x z)).restrict (MissS (Strip z x ε))) := by
  set S := MissS (Strip z x ε) with hS
  have hm0 : 0 < min (min ε g) (-x) / 4 :=
    div_pos (lt_min (lt_min hε hg) (neg_pos.2 hx)) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - z) / (min (min ε g) (-x) / 4))
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set h := (x - z) / ((n : ℝ) + 2) with hhdef
  have hh0 : 0 < h := div_pos (by linarith) hn2
  have hmε : min (min ε g) (-x) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hmg : min (min ε g) (-x) ≤ g := (min_le_left _ _).trans (min_le_right _ _)
  have hmx : min (min ε g) (-x) ≤ -x := min_le_right _ _
  have hhm : 4 * h ≤ min (min ε g) (-x) := by
    have h1 := (div_lt_iff₀ hm0).1 hn
    have h2 : x - z ≤ ((n : ℝ) + 2) * (min (min ε g) (-x) / 4) := by nlinarith
    have h3 : h ≤ min (min ε g) (-x) / 4 := by
      rw [hhdef, div_le_iff₀ hn2]
      linarith
    linarith
  set N := (n : ℝ) * h with hNdef
  have hN0 : 0 ≤ N := mul_nonneg (Nat.cast_nonneg n) hh0.le
  have hz : z = x - N - 2 * h := by
    have hn2' : (n : ℝ) + 2 ≠ 0 := hn2.ne'
    have : ((n : ℝ) + 2) * h = x - z := by
      rw [hhdef]
      field_simp
    rw [hNdef]
    linarith
  have hwgap : ∀ b, z ≤ b → ∀ e ∈ w.left, e.1 ≤ b ∨ x ≤ e.1 := fun b hb e he =>
    (hmk e.1 (mem_marks_of_left he)).imp (fun h1 => h1.trans hb) id
  have hready : ∀ b, z ≤ b → b ≤ x → (moveL w x b).ready := fun b hb1 hb2 =>
    ready_moveL hw hx (by linarith) hb2 (hwgap b hb1)
  have hcompose : ∀ b c, z < b → b ≤ x → moveL (moveL w x b) b c = moveL w x c := by
    intro b c hb1 hb2
    refine moveL_moveL w ?_
    rcases hb2.lt_or_eq with hlt | heq
    · refine Or.inr fun e he hea => ?_
      rcases hmk e.1 (mem_marks_of_left he) with h1 | h1
      · linarith
      · linarith
    · exact Or.inl heq
  /- one box comparison, restricted to `S` -/
  have hone : ∀ b c, z ≤ c → c < b → z < b → b ≤ x → 2 * (b - c) < -((b + c) / 2) →
      (b + c) / 2 - 2 * (b - c) > z - g → (b + c) / 2 + 2 * (b - c) < x + g →
      ((b + c) / 2 - 2 * (b - c) > z ∨ c = z) → 2 * (b - c) ≤ ε →
      Equivalent ((chordal k (moveL w x b)).restrict S) ((chordal k (moveL w x c)).restrict S) := by
    intro b c hc hcb hb1 hb2 hval hlow hup hlow' hρε
    have hcmp := comparison_moveL (w := moveL w x b) (hready b hb1.le hb2) hcb (by linarith)
      (by rw [abs_of_neg (by linarith)]; exact hval) ?_ ?_
    · rw [hcompose b c hb1 hb2] at hcmp
      refine equiv_restrict_mono ?_ (chordal_restrict_equiv hcomp hcmp)
      exact missS_subset (union_subset_strip (by linarith) (by linarith) hρε)
    · intro e he
      rcases mem_left_moveL he with h1 | ⟨h1, _⟩
      · exact Or.inr h1.ge
      · rcases hmk e.1 h1 with h3 | h3
        · exact Or.inl (h3.trans hc)
        · exact Or.inr (hb2.trans h3)
    · intro t ht hbox
      have hb := abs_le.1 hbox
      rcases mem_marks_moveL' hw.1 hx ht with rfl | ⟨h1, h2⟩
      · exact ⟨hcb.le, le_rfl⟩
      · rcases hmk t h1 with h3 | h3
        · rcases h3.lt_or_eq with h4 | h4
          · have := hlo t h1 h4
            exfalso
            linarith
          · rcases hlow' with h5 | h5
            · exfalso
              linarith
            · rw [h4, ← h5]
              exact ⟨le_rfl, hcb.le⟩
        · have h4 : x < t := lt_of_le_of_ne h3 (Ne.symm h2)
          have := hhi t h1 h4
          exfalso
          linarith
  /- the steps of length `h` -/
  have hpos : ∀ j : ℕ, j ≤ n → Equivalent ((chordal k w).restrict S)
      ((chordal k (moveL w x (x - (j : ℝ) * h))).restrict S) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, sub_zero, moveL_self]
      exact equiv_refl _
    | succ j ih =>
      intro hj
      have hJ0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh0.le
      have hjn : (j : ℝ) * h + h ≤ N := by
        calc (j : ℝ) * h + h = ((j : ℝ) + 1) * h := by ring
          _ ≤ (n : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh0.le
          _ = N := hNdef.symm
      have hcast : x - ((j + 1 : ℕ) : ℝ) * h = x - (j : ℝ) * h - h := by
        push_cast
        ring
      rw [hcast]
      refine equiv_trans (ih (Nat.le_of_succ_le hj))
        (hone (x - (j : ℝ) * h) (x - (j : ℝ) * h - h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl ?_) ?_)
      all_goals linarith
  /- the last step of length `2 h` -/
  have hlast := hone (x - N) z le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (Or.inr rfl) (by linarith)
  exact equiv_trans (hpos n le_rfl) hlast

end IGBlueprint.Lib.N6_3Interval
