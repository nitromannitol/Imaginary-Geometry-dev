import IGBlueprint.Lib.N6_1Sum

/-!
# Node 6.1: one side of a comparison

On one side of the real line (positions `≥ 0`, the left side after `x ↦ −x`), a comparison gives
two lists of marks whose cumulative weights agree at `0` and off the balls, the balls being
disjoint and the marks inside a ball within `δ r` of its center (`SideCmp`).

* `cen c r x`: the center of the ball on this side containing `x`, or `x` itself;
* `msum_sub_eq_cen`: for every `ψ`, the difference of the two weighted sums of `ψ` only sees
  `ψ x − ψ (cen x)`;
* `sideCmp_right`, `sideCmp_left`: a comparison gives the two sides.
-/

set_option autoImplicit false
noncomputable section

open Set Finset

namespace IGBlueprint.Lib.N6_1

open IGBlueprint

/-! ### Centers of the balls -/

section Cen

variable {n : ℕ}

/-- The center of the ball of positive center containing `x`, or `x` itself. -/
def cen (c r : Fin n → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ i, 0 < c i ∧ x ∈ Icc (c i - r i) (c i + r i) then c h.choose else x

theorem disjoint_Icc_of {c r : Fin n → ℝ} (hd : ∀ i j, i ≠ j → r i + r j < |c i - c j|) {i j : Fin n}
    (hij : i ≠ j) : Disjoint (Icc (c i - r i) (c i + r i)) (Icc (c j - r j) (c j + r j)) := by
  refine Set.disjoint_left.2 fun y hi hj => ?_
  have h := hd i j hij
  have h1 : |c i - c j| ≤ |c i - y| + |y - c j| := abs_sub_le _ _ _
  have h2 : |c i - y| ≤ r i := by rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
  have h3 : |y - c j| ≤ r j := by rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
  linarith

theorem cen_eq {c r : Fin n → ℝ} (hd : ∀ i j, i ≠ j → r i + r j < |c i - c j|) {x : ℝ} {i : Fin n}
    (hi : 0 < c i) (hx : x ∈ Icc (c i - r i) (c i + r i)) : cen c r x = c i := by
  have h : ∃ i, 0 < c i ∧ x ∈ Icc (c i - r i) (c i + r i) := ⟨i, hi, hx⟩
  rw [cen, dif_pos h]
  by_contra hne
  have hji : h.choose ≠ i := fun e => hne (by rw [e])
  exact Set.disjoint_left.1 (disjoint_Icc_of hd hji) h.choose_spec.2 hx

theorem cen_of_not {c r : Fin n → ℝ} {x : ℝ}
    (hx : ∀ i, 0 < c i → x ∉ Icc (c i - r i) (c i + r i)) : cen c r x = x := by
  rw [cen, dif_neg]
  rintro ⟨i, hi, hxi⟩
  exact hx i hi hxi

theorem cen_cases (c r : Fin n → ℝ) (x : ℝ) :
    (∃ i, 0 < c i ∧ x ∈ Icc (c i - r i) (c i + r i) ∧ cen c r x = c i) ∨ cen c r x = x := by
  by_cases h : ∃ i, 0 < c i ∧ x ∈ Icc (c i - r i) (c i + r i)
  · left
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by rw [cen, dif_pos h]⟩
  · right
    rw [cen, dif_neg h]

end Cen

/-! ### The side data of a comparison -/

/-- **One side of a comparison**: balls `(c i, r i)` (only those with `c i > 0` lie on this
side), two lists of marks of nonnegative positions confined to `δ r` inside each ball, with the
same cumulative weight at `0` and off the balls. -/
structure SideCmp {n : ℕ} (c r : Fin n → ℝ) (δ : ℝ) (l₁ l₂ : Marks) : Prop where
  rpos : ∀ i, 0 < r i
  rlt : ∀ i, r i < |c i|
  disj : ∀ i j, i ≠ j → r i + r j < |c i - c j|
  δ0 : 0 ≤ δ
  δ4 : δ ≤ 1 / 4
  nonneg₁ : ∀ p ∈ l₁, 0 ≤ p.1
  nonneg₂ : ∀ p ∈ l₂, 0 ≤ p.1
  conf : ∀ x ∈ posSet l₁ ∪ posSet l₂, ∀ i, |x - c i| ≤ r i → |x - c i| ≤ δ * r i
  cum0 : ccum l₁ 0 = ccum l₂ 0
  cumO : ∀ y, 0 < y → (∀ i, 0 < c i → y ∉ Icc (c i - r i) (c i + r i)) → ccum l₁ y = ccum l₂ y

namespace SideCmp

variable {n : ℕ} {c r : Fin n → ℝ} {δ : ℝ} {l₁ l₂ : Marks}

theorem sub_pos_of (h : SideCmp c r δ l₁ l₂) {i : Fin n} (hi : 0 < c i) : 0 < c i - r i := by
  have := h.rlt i
  rw [abs_of_pos hi] at this
  linarith

open Classical in
/-- **Only the deviations from the centers count.** -/
theorem msum_sub_eq_cen (h : SideCmp c r δ l₁ l₂) (ψ : ℝ → ℝ) :
    msum l₁ ψ - msum l₂ ψ =
      msum l₁ (fun x => ψ x - ψ (cen c r x)) - msum l₂ (fun x => ψ x - ψ (cen c r x)) := by
  have hc : msum l₁ (fun x => ψ (cen c r x)) = msum l₂ (fun x => ψ (cen c r x)) := by
    refine msum_eq_of_cum (S := Finset.univ.filter fun i => 0 < c i)
      (α := fun i => c i - r i) (β := fun i => c i + r i) h.nonneg₁ h.nonneg₂
      (fun b hb => h.sub_pos_of (Finset.mem_filter.1 hb).2)
      (fun b _ b' _ hbb => disjoint_Icc_of h.disj hbb) h.cum0
      (fun y hy hO => h.cumO y hy fun i hi => hO i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
      (fun b hb x _ x' _ hx hx' => ?_)
    have hb' := (Finset.mem_filter.1 hb).2
    rw [cen_eq h.disj hb' hx, cen_eq h.disj hb' hx']
  rw [msum_sub, msum_sub, hc]
  ring

/-- A position of one of the two lists. -/
theorem conf_of_mem (h : SideCmp c r δ l₁ l₂) {p : ℝ × ℝ} (hp : p ∈ l₁ ∨ p ∈ l₂) {i : Fin n}
    (hx : p.1 ∈ Icc (c i - r i) (c i + r i)) : |p.1 - c i| ≤ δ * r i :=
  h.conf _ (mem_posSet_union hp) i (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])

end SideCmp

/-! ### The two sides of a comparison -/

/-- Negated positions. -/
def negM (l : Marks) : Marks := l.map fun p => (-p.1, p.2)

theorem length_negM (l : Marks) : (negM l).length = l.length := List.length_map _

theorem get_negM (l : Marks) (i : Fin (negM l).length) :
    (negM l).get i = (-(l.get (Fin.cast (length_negM l) i)).1, (l.get (Fin.cast (length_negM l) i)).2) := by
  have e : (negM l).get i = (negM l)[i.1] := rfl
  rw [e]
  simp [negM]
  exact ⟨rfl, rfl⟩

theorem msum_negM (l : Marks) (f : ℝ → ℝ) : msum (negM l) f = msum l (fun x => f (-x)) := by
  unfold msum
  refine Fintype.sum_equiv (finCongr (length_negM l)) _ _ fun i => ?_
  rw [get_negM]
  rfl

theorem ccum_negM (l : Marks) (y : ℝ) : ccum (negM l) y = ccum l y := by
  unfold ccum
  refine Fintype.sum_equiv (finCongr (length_negM l)) _ _ fun i => ?_
  rw [get_negM]
  simp only [abs_neg]
  rfl

theorem mem_negM {l : Marks} {p : ℝ × ℝ} (hp : p ∈ negM l) : (-p.1, p.2) ∈ l := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  simpa using hq

theorem exists_get_of_mem_posSet {l : Marks} {x : ℝ} (hx : x ∈ posSet l) :
    ∃ i : Fin l.length, (l.get i).1 = x := by
  unfold posSet at hx
  rw [List.mem_toFinset] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := List.get_of_mem hp
  exact ⟨i, rfl⟩

theorem mem_marks_right {w : Word} {x : ℝ} (hx : x ∈ posSet w.right) : x ∈ w.marks := by
  obtain ⟨i, rfl⟩ := exists_get_of_mem_posSet hx
  exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem mem_marks_left {w : Word} {x : ℝ} (hx : x ∈ posSet (negM w.left)) : -x ∈ w.marks := by
  obtain ⟨i, rfl⟩ := exists_get_of_mem_posSet hx
  refine Or.inr (Or.inl ⟨Fin.cast (length_negM _) i, ?_⟩)
  rw [get_negM]
  simp [Word.xL]

theorem nonneg_right {w : Word} (hw : w.ordered) : ∀ p ∈ w.right, 0 ≤ p.1 := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.get_of_mem hp
  exact hw.2.2.2 i

theorem nonneg_left {w : Word} (hw : w.ordered) : ∀ p ∈ negM w.left, 0 ≤ p.1 := by
  intro p hp
  have h := mem_negM hp
  obtain ⟨i, hi⟩ := List.get_of_mem h
  have := hw.2.1 i
  simp only [Word.xL, hi] at this
  linarith

theorem union_of_far {L : Boxes} {z : ℂ} (h : ∀ i, L.r i < ‖z - (L.x i : ℂ)‖) : pt z ∉ L.union := by
  rintro ⟨-, -, i, hi⟩
  exact absurd hi (not_le.2 (h i))

/-- **The right side of a comparison.** -/
theorem sideCmp_right {L : Boxes} {w v : Word} {δ : ℝ} (h : L.comparison w v δ) :
    SideCmp L.x L.r δ w.right v.right := by
  obtain ⟨hL, hδ0, hδ4, hw, hv, hcw, hcv, h0, hO⟩ := h
  refine ⟨fun i => (hL.1 i).1, fun i => (hL.1 i).2, hL.2, hδ0, hδ4, nonneg_right hw.1,
    nonneg_right hv.1, fun x hx i hxi => ?_, h0 .right, fun y hy hyO => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact hcw x (mem_marks_right hx) i hxi
    · exact hcv x (mem_marks_right hx) i hxi
  · have hr : y ∈ Side.right.ray := by simp [Side.ray, Side.sign, hy]
    have hU : realPt y ∉ L.union := by
      refine union_of_far fun i => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hri := (hL.1 i).1
      rcases lt_or_gt_of_ne (show L.x i ≠ 0 from fun e => by
        have := hL.1 i; rw [e, abs_zero] at this; linarith [this.1]) with hneg | hpos
      · have := (hL.1 i).2
        rw [abs_of_neg hneg] at this
        rw [abs_of_pos (by linarith)]
        linarith
      · have hn := hyO i hpos
        simp only [Set.mem_Icc, not_and_or, not_le] at hn
        rcases hn with hn | hn
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
    have := hO .right y hr hU
    rwa [abs_of_pos hy] at this

/-- **The left side of a comparison**, after `x ↦ −x`. -/
theorem sideCmp_left {L : Boxes} {w v : Word} {δ : ℝ} (h : L.comparison w v δ) :
    SideCmp (fun i => -L.x i) L.r δ (negM w.left) (negM v.left) := by
  obtain ⟨hL, hδ0, hδ4, hw, hv, hcw, hcv, h0, hO⟩ := h
  refine ⟨fun i => (hL.1 i).1, fun i => by rw [abs_neg]; exact (hL.1 i).2,
    fun i j hij => by
      rw [show -L.x i - -L.x j = -(L.x i - L.x j) by ring, abs_neg]; exact hL.2 i j hij,
    hδ0, hδ4, nonneg_left hw.1, nonneg_left hv.1, fun x hx i hxi => ?_, ?_, fun y hy hyO => ?_⟩
  · have e : |x - -L.x i| = |-x - L.x i| := by
      rw [show -x - L.x i = -(x - -L.x i) by ring, abs_neg]
    rw [e] at hxi ⊢
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hcw (-x) (mem_marks_left hx) i hxi
    · exact hcv (-x) (mem_marks_left hx) i hxi
  · rw [ccum_negM, ccum_negM]
    exact h0 .left
  · have hr : -y ∈ Side.left.ray := by simp [Side.ray, Side.sign, hy]
    have hU : realPt (-y) ∉ L.union := by
      refine union_of_far fun i => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hri := (hL.1 i).1
      rcases lt_or_gt_of_ne (show L.x i ≠ 0 from fun e => by
        have := hL.1 i; rw [e, abs_zero] at this; linarith [this.1]) with hneg | hpos
      · have hn := hyO i (by linarith)
        simp only [Set.mem_Icc, not_and_or, not_le] at hn
        rcases hn with hn | hn
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · have := (hL.1 i).2
        rw [abs_of_pos hpos] at this
        rw [abs_of_neg (by linarith)]
        linarith
    have := hO .left (-y) hr hU
    rw [abs_neg, abs_of_pos hy] at this
    rw [ccum_negM, ccum_negM]
    exact this

end IGBlueprint.Lib.N6_1
