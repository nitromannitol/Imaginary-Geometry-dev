import IGBlueprint.Lib.N14_1FinTrcTrfDefs
import IGBlueprint.Lib.N14_1Cum

/-!
# A word moved by a monotone map of the line

`push g w`: the marks of `w` are moved by a monotone map `g` with `g 0 = 0`, the weights stay. Marks can come together. The word stays
legal and bounded (`push_legal`, `push_bdd`), and the readings are those of `w` at the points which `g` does not collapse (`push_cum`).
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint

variable {g : ℝ → ℝ} {w : Word} {i : Side}

/-- The word with the marks moved by `g`. -/
def push (g : ℝ → ℝ) (w : Word) : Word := ⟨w.left.map fun m => (g m.1, m.2), w.right.map fun m => (g m.1, m.2)⟩

theorem push_side (i : Side) : (push g w).atSide i = (w.atSide i).map fun m => (g m.1, m.2) := by cases i <;> rfl

theorem push_ordered (hg : Monotone g) (h0 : g 0 = 0) (hw : w.ordered) : (push g w).ordered := by
  have hl : ∀ j : Fin (push g w).left.length, ∃ j' : Fin w.left.length, j'.1 = j.1 ∧ (push g w).xL j = g (w.xL j') := fun j =>
    ⟨⟨j.1, by have := j.2; simpa [push] using this⟩, rfl, by
      show ((w.left.map fun m => (g m.1, m.2))[j.1]'(j.2)).1 = g (w.left[j.1]'(by have := j.2; simpa [push] using this)).1
      exact congrArg Prod.fst (List.getElem_map (fun m : ℝ × ℝ => (g m.1, m.2)))⟩
  have hr : ∀ j : Fin (push g w).right.length, ∃ j' : Fin w.right.length, j'.1 = j.1 ∧ (push g w).xR j = g (w.xR j') := fun j =>
    ⟨⟨j.1, by have := j.2; simpa [push] using this⟩, rfl, by
      show ((w.right.map fun m => (g m.1, m.2))[j.1]'(j.2)).1 = g (w.right[j.1]'(by have := j.2; simpa [push] using this)).1
      exact congrArg Prod.fst (List.getElem_map (fun m : ℝ × ℝ => (g m.1, m.2)))⟩
  refine ⟨fun a b hab => ?_, fun a => ?_, fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨a', ea, e1⟩ := hl a; obtain ⟨b', eb, e2⟩ := hl b
    rw [e1, e2]; exact hg (hw.1 (show a'.1 ≤ b'.1 by rw [ea, eb]; exact hab))
  · obtain ⟨a', -, e1⟩ := hl a
    rw [e1, ← h0]; exact hg (hw.2.1 a')
  · obtain ⟨a', ea, e1⟩ := hr a; obtain ⟨b', eb, e2⟩ := hr b
    rw [e1, e2]; exact hg (hw.2.2.1 (show a'.1 ≤ b'.1 by rw [ea, eb]; exact hab))
  · obtain ⟨a', -, e1⟩ := hr a
    rw [e1, ← h0]; exact hg (hw.2.2.2 a')

/-- **The reading at a point which is not collapsed.** -/
theorem push_cum {r r' : ℝ} (h : ∀ m ∈ w.atSide i, |g m.1| ≤ r ↔ |m.1| ≤ r') : (push g w).cum i r = w.cum i r' := by
  rw [N14_1.cum_list', N14_1.cum_list', push_side, List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_apply, h m hm]

theorem side_sign (hw : w.ordered) {m : ℝ × ℝ} (hm : m ∈ w.atSide i) : 0 ≤ i.sign * m.1 := by
  cases i
  · obtain ⟨j, hj⟩ := List.get_of_mem hm
    have h1 : m.1 ≤ 0 := by rw [← hj]; exact hw.2.1 j
    show 0 ≤ (-1 : ℝ) * m.1; linarith
  · obtain ⟨j, hj⟩ := List.get_of_mem hm
    have h1 : 0 ≤ m.1 := by rw [← hj]; exact hw.2.2.2 j
    show 0 ≤ (1 : ℝ) * m.1; linarith

/-- On one side a monotone map keeps the order of the distances from the origin. -/
theorem push_abs (hg : Monotone g) (h0 : g 0 = 0) {x y : ℝ} (hx : 0 ≤ i.sign * x) (hy : 0 ≤ i.sign * y) (h : |x| ≤ |y|) : |g x| ≤ |g y| := by
  cases i
  · have hx' : x ≤ 0 := by have : 0 ≤ (-1 : ℝ) * x := hx; linarith
    have hy' : y ≤ 0 := by have : 0 ≤ (-1 : ℝ) * y := hy; linarith
    rw [abs_of_nonpos hx', abs_of_nonpos hy'] at h
    rw [abs_of_nonpos (h0 ▸ hg hx'), abs_of_nonpos (h0 ▸ hg hy')]
    linarith [hg (show y ≤ x by linarith)]
  · have hx' : 0 ≤ x := by have : 0 ≤ (1 : ℝ) * x := hx; linarith
    have hy' : 0 ≤ y := by have : 0 ≤ (1 : ℝ) * y := hy; linarith
    rw [abs_of_nonneg hx', abs_of_nonneg hy'] at h
    rw [abs_of_nonneg (h0 ▸ hg hx'), abs_of_nonneg (h0 ▸ hg hy')]
    exact hg h

/-- Every reading of the moved word is a reading of the word. -/
theorem push_read (hg : Monotone g) (h0 : g 0 = 0) (hw : w.ordered) {r : ℝ} :
    (∃ r', 0 ≤ r' ∧ (push g w).cum i r = w.cum i r') ∨ (push g w).cum i r = 0 := by
  classical
  by_cases hn : ∃ m ∈ w.atSide i, |g m.1| ≤ r
  · left
    obtain ⟨m, hm, hmax⟩ := ((w.atSide i).toFinset.filter fun m => |g m.1| ≤ r).exists_max_image (fun m => |m.1|) (by
      obtain ⟨m, hm, h⟩ := hn; exact ⟨m, by simp [hm, h]⟩)
    simp only [Finset.mem_filter, List.mem_toFinset] at hm hmax
    refine ⟨|m.1|, abs_nonneg _, push_cum fun m' hm' => ⟨fun h => hmax m' ⟨hm', h⟩, fun h => ?_⟩⟩
    exact (push_abs hg h0 (side_sign hw hm') (side_sign hw hm.1) h).trans hm.2
  · right
    push Not at hn
    rw [N14_1.cum_list', push_side, List.map_map, List.sum_eq_zero]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp_apply, ite_eq_right (not_le.2 (hn m hm))]

theorem push_legal (hg : Monotone g) (h0 : g 0 = 0) (hw : w.legal) : (push g w).legal := by
  refine ⟨push_ordered hg h0 hw.1, fun i r _ => ?_⟩
  rcases push_read (i := i) hg h0 hw.1 (r := r) with ⟨r', hr', e⟩ | e
  · rw [e]; exact hw.2 i r' hr'
  · rw [e]; norm_num

theorem push_bdd (hg : Monotone g) (h0 : g 0 = 0) (hw : w.ordered) {f f' : SphereMap} {N : ℕ} {B : ℝ} (h : ChordData.bounded ⟨w, f⟩ N B) :
    ChordData.bounded ⟨push g w, f'⟩ N B := by
  intro i
  refine ⟨by show ((push g w).atSide i).length ≤ N; rw [push_side, List.length_map]; exact (h i).1, fun r _ => ?_⟩
  rcases push_read (i := i) hg h0 hw (r := r) with ⟨r', hr', e⟩ | e
  · show |(push g w).cum i r| ≤ B; rw [e]; exact (h i).2 r' hr'
  · show |(push g w).cum i r| ≤ B; rw [e, abs_zero]; exact (abs_nonneg _).trans ((h i).2 0 le_rfl)

theorem push_mark {x : ℝ} (hx : x ∈ (push g w).marks) : x = 0 ∨ ∃ i : Side, ∃ m ∈ w.atSide i, g m.1 = x := by
  have h : x = 0 ∨ ∃ i : Side, ∃ m ∈ (push g w).atSide i, m.1 = x := by
    rcases hx with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact .inl h
    · exact .inr ⟨.left, _, List.get_mem (push g w).left i, rfl⟩
    · exact .inr ⟨.right, _, List.get_mem (push g w).right i, rfl⟩
  rcases h with h | ⟨i, m, hm, e⟩
  · exact .inl h
  · rw [push_side] at hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact .inr ⟨i, m', hm', e⟩

end IGBlueprint.Lib.N14_1FinTrc
