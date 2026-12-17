import IGBlueprint.Boundary
import IGBlueprint.Derivatives

/-!
# Node 7.1: the boundary data of the reversed word

* `marksF w`: the marks of a word as a finite set (`coe_marksF`: it is `w.marks`).
* `stepsOf q w`: the boundary steps of a word at variance `q` (`stepsOf_valid`).
* `heights_check`: off zero, the heights of `w.check` at `y` are minus the heights of `w` at
  `-y⁻¹` (negating the field and exchanging the ends, IG.tex 2691-2692).
* `mem_marks_check`: a point off the marks of `w.check` is sent by `y ↦ -y⁻¹` off the marks of `w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_1H

open IGBlueprint

/-! ### Sums over the marks of a side -/

theorem sum_filter_get (l : Marks) (p : ℝ → Prop) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin l.length => p (l.get i).1), (l.get i).2) =
      (l.map fun m => if p m.1 then m.2 else 0).sum := by
  rw [Finset.sum_filter]
  exact Fin.sum_univ_fun_getElem l (fun m => if p m.1 then m.2 else 0)

theorem sum_get (l : Marks) : (∑ i : Fin l.length, (l.get i).2) = (l.map Prod.snd).sum :=
  Fin.sum_univ_fun_getElem l Prod.snd

/-- The heights of a word, as list sums. -/
theorem heights_eq (w : Word) (q x : ℝ) :
    w.heights q x = if x < 0 then
      -(Real.pi / Real.sqrt q) * (1 + (w.left.map fun m => if x < m.1 then m.2 else 0).sum)
    else (Real.pi / Real.sqrt q) * (1 + (w.right.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  rw [← sum_filter_get w.left (fun v => x < v), ← sum_filter_get w.right (fun v => v ≤ x)]
  rfl

/-- The tail of a checked side, as a sum over the original side. -/
theorem sum_tail (l : Marks) (F : ℝ × ℝ → ℝ) :
    (((l.filter fun m => m.1 ≠ 0).reverse.map fun m => (-(m.1)⁻¹, -m.2)).map F).sum =
      (l.map fun m => if m.1 ≠ 0 then F (-(m.1)⁻¹, -m.2) else 0).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 = 0
    · rw [List.filter_cons_of_neg (by simp [ha]), ih, List.map_cons, List.sum_cons,
        if_neg (not_not.2 ha), zero_add]
    · rw [List.filter_cons_of_pos (by simp [ha]), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons, if_pos ha]
      rfl

theorem total_eq (w : Word) (s : Side) : w.total s = ((w.atSide s).map Prod.snd).sum :=
  sum_get _

/-- **The heights of the reversed word.** -/
theorem heights_check (w : Word) (hw : w.ordered) (q : ℝ) {y : ℝ} (hy : y ≠ 0) :
    w.check.heights q y = -(w.heights q (-y⁻¹)) := by
  obtain ⟨-, hL, -, hR⟩ := hw
  rw [heights_eq, heights_eq]
  rcases lt_or_gt_of_ne hy with hy | hy
  · -- `y < 0`: the new left side is the old right side
    have hx : ¬ (-y⁻¹ < 0) := by
      have : 0 < -y⁻¹ := neg_pos.2 (inv_lt_zero.2 hy)
      linarith
    rw [if_pos hy, if_neg hx]
    show -(Real.pi / Real.sqrt q) * (1 + ((w.checkSide .right).map _).sum) = _
    unfold Word.checkSide
    rw [List.map_cons, List.sum_cons, sum_tail, total_eq]
    simp only [if_pos hy]
    have hsum : ((w.atSide .right).map Prod.snd).sum +
        ((w.atSide .right).map fun m => if m.1 ≠ 0 then (if y < -(m.1)⁻¹ then -m.2 else 0)
          else 0).sum = (w.right.map fun m => if m.1 ≤ -y⁻¹ then m.2 else 0).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      have hm0 : 0 ≤ m.1 := by
        have hm' : m ∈ w.right := hm
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm'
        exact hR i
      rcases eq_or_lt_of_le hm0 with h0 | h0
      · have : m.1 ≤ -y⁻¹ := by rw [← h0]; exact (neg_pos.2 (inv_lt_zero.2 hy)).le
        rw [if_neg (by rw [← h0]; simp : ¬ m.1 ≠ 0), if_pos this, add_zero]
      · have hne : m.1 ≠ 0 := h0.ne'
        have key : y < -(m.1)⁻¹ ↔ ¬ m.1 ≤ -y⁻¹ := by
          rw [not_le, lt_neg, neg_lt, inv_lt_comm₀ h0 (neg_pos.2 hy), inv_neg]
          exact neg_lt
        by_cases h : m.1 ≤ -y⁻¹
        · simp [hne, h, key.not.2 (not_not.2 h)]
        · simp [hne, h, key.2 h]
    rw [hsum, neg_mul]
  · -- `y > 0`: the new right side is the old left side
    have hx : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 hy)
    rw [if_neg (not_lt.2 hy.le), if_pos hx]
    show (Real.pi / Real.sqrt q) * (1 + ((w.checkSide .left).map _).sum) = _
    unfold Word.checkSide
    rw [List.map_cons, List.sum_cons, sum_tail, total_eq]
    simp only [if_pos hy.le]
    have hsum : ((w.atSide .left).map Prod.snd).sum +
        ((w.atSide .left).map fun m => if m.1 ≠ 0 then (if -(m.1)⁻¹ ≤ y then -m.2 else 0)
          else 0).sum = (w.left.map fun m => if -y⁻¹ < m.1 then m.2 else 0).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      have hm0 : m.1 ≤ 0 := by
        have hm' : m ∈ w.left := hm
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm'
        exact hL i
      rcases eq_or_lt_of_le hm0 with h0 | h0
      · simp [h0, hx]
      · have hne : m.1 ≠ 0 := h0.ne
        have key : -(m.1)⁻¹ ≤ y ↔ ¬ -y⁻¹ < m.1 := by
          rw [not_lt, show -(m.1)⁻¹ = (-m.1)⁻¹ by rw [inv_neg], inv_le_comm₀ (neg_pos.2 h0) hy,
            le_neg]
        by_cases h : -y⁻¹ < m.1
        · simp [hne, h, key.not.2 (not_not.2 h)]
        · simp [hne, h, key.2 h]
    rw [hsum, neg_mul, neg_neg]

/-! ### Marks -/

theorem mem_marks (w : Word) (x : ℝ) :
    x ∈ w.marks ↔ x = 0 ∨ (∃ m ∈ w.left, m.1 = x) ∨ ∃ m ∈ w.right, m.1 = x := by
  unfold Word.marks InteractingSLE.forceJumpSet
  simp only [mem_insert_iff, mem_union, mem_range, Word.xL, Word.xR]
  constructor
  · rintro (h | ⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨_, List.get_mem _ _, hi⟩)
    · exact Or.inr (Or.inr ⟨_, List.get_mem _ _, hi⟩)
  · rintro (h | ⟨m, hm, hx⟩ | ⟨m, hm, hx⟩)
    · exact Or.inl h
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      exact Or.inr (Or.inl ⟨i, hx⟩)
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      exact Or.inr (Or.inr ⟨i, hx⟩)

/-- A point off the marks of the reversed word goes off the marks of the word. -/
theorem notMem_marks_check (w : Word) {y : ℝ} (hy : y ∉ w.check.marks) :
    y ≠ 0 ∧ -y⁻¹ ∉ w.marks := by
  rw [mem_marks] at hy
  push Not at hy
  obtain ⟨h0, hl, hr⟩ := hy
  refine ⟨h0, fun hx => ?_⟩
  have hx0 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h0)
  rw [mem_marks] at hx
  have hinv : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, inv_inv, neg_neg]
  rcases hx with hx | ⟨m, hm, hmx⟩ | ⟨m, hm, hmx⟩
  · exact hx0 hx
  · -- a left mark of `w` is a right mark of `w.check`
    refine hr (-(m.1)⁻¹, -m.2) ?_ (by rw [hmx, hinv])
    show _ ∈ w.checkSide .left
    unfold Word.checkSide
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, List.mem_reverse.2 ?_, rfl⟩)
    exact List.mem_filter.2 ⟨hm, by simp [hmx, hx0]⟩
  · refine hl (-(m.1)⁻¹, -m.2) ?_ (by rw [hmx, hinv])
    show _ ∈ w.checkSide .right
    unfold Word.checkSide
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, List.mem_reverse.2 ?_, rfl⟩)
    exact List.mem_filter.2 ⟨hm, by simp [hmx, hx0]⟩

/-- The marks of a word, as a finite set. -/
def marksF (w : Word) : Finset ℝ :=
  insert 0 ((w.left.map Prod.fst).toFinset ∪ (w.right.map Prod.fst).toFinset)

theorem coe_marksF (w : Word) : (marksF w : Set ℝ) = w.marks := by
  ext x
  rw [mem_marks]
  simp [marksF, eq_comm]

theorem finite_marks (w : Word) : w.marks.Finite := by
  rw [← coe_marksF]
  exact Finset.finite_toSet _

/-- The boundary steps of a word. -/
def stepsOf (q : ℝ) (w : Word) : Steps := ⟨w.heights q, marksF w⟩

/-- Off the marks the heights are locally constant. -/
theorem stepsOf_valid (q : ℝ) (w : Word) : (stepsOf q w).valid := by
  intro y hy
  have hy' : y ∉ w.marks := by rw [← coe_marksF]; exact hy
  rw [mem_marks] at hy'
  push Not at hy'
  obtain ⟨h0, hl, hr⟩ := hy'
  have hsgn : ∀ᶠ z in 𝓝 y, (z < 0 ↔ y < 0) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact ⟨fun _ => h, fun _ => hz⟩
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact ⟨fun h' => absurd h' (not_lt.2 (le_of_lt hz)), fun h' => absurd h' (not_lt.2 h.le)⟩
  have hL : ∀ m ∈ w.left, ∀ᶠ z in 𝓝 y, (z < m.1 ↔ y < m.1) := by
    intro m hm
    rcases lt_or_gt_of_ne (hl m hm).symm with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact ⟨fun _ => h, fun _ => hz⟩
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact ⟨fun h' => absurd h' (not_lt.2 hz.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  have hR : ∀ m ∈ w.right, ∀ᶠ z in 𝓝 y, (m.1 ≤ z ↔ m.1 ≤ y) := by
    intro m hm
    rcases lt_or_gt_of_ne (hr m hm) with h | h
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact ⟨fun _ => h.le, fun _ => hz.le⟩
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact ⟨fun h' => absurd h' (not_le.2 hz), fun h' => absurd h' (not_le.2 h)⟩
  have hL' : ∀ᶠ z in 𝓝 y, ∀ m ∈ w.left, (z < m.1 ↔ y < m.1) :=
    (Filter.eventually_all_finite w.left.finite_toSet).2 hL
  have hR' : ∀ᶠ z in 𝓝 y, ∀ m ∈ w.right, (m.1 ≤ z ↔ m.1 ≤ y) :=
    (Filter.eventually_all_finite w.right.finite_toSet).2 hR
  filter_upwards [hsgn, hL', hR'] with z hz hzl hzr
  show w.heights q z = w.heights q y
  rw [heights_eq, heights_eq]
  have e1 : (w.left.map fun m => if z < m.1 then m.2 else 0) =
      w.left.map fun m => if y < m.1 then m.2 else 0 :=
    List.map_congr_left fun m hm => by simp only [hzl m hm]
  have e2 : (w.right.map fun m => if m.1 ≤ z then m.2 else 0) =
      w.right.map fun m => if m.1 ≤ y then m.2 else 0 :=
    List.map_congr_left fun m hm => by simp only [hzr m hm]
  simp only [hz, e1, e2]

end IGBlueprint.Lib.N7_1H
