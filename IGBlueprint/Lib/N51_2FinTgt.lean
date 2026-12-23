import IGBlueprint.Lib.N51_2FinChr
import IGBlueprint.Lib.N6_3Zero

/-!
# Node 51.2: the marks and the weights of a word seen from a target which is not a mark

`tgt_mark`: the map to the target sends each mark of the retargeted word to a mark, to `0` or to infinity.
`tgt_total`: the weights of the retargeted word add up to `K - 6`.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_3 (mob wt wt_new_left wt_new_right wt_true wt_congr)

/-- The boundary points of a word which are not in the interior of a good arc. -/
def special (w : Word) : Set Sph := {pt 0, pole} ∪ realPt '' w.marks

theorem mem_marks {w : Word} {x : ℝ} (h : (∃ m ∈ w.left, m.1 = x) ∨ ∃ m ∈ w.right, m.1 = x) : x ∈ w.marks := by
  rcases h with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨i, rfl⟩ := List.get_of_mem hm
    exact Or.inr (Or.inl ⟨i, rfl⟩)
  · obtain ⟨i, rfl⟩ := List.get_of_mem hm
    exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem positive_mark (w : Word) (K : ℝ) {e : ℝ} (hw : w.ordered) (he : 0 < e) :
    ∀ m ∈ (w.positiveTarget K e).left ++ (w.positiveTarget K e).right,
      m.1 = -e ∨ ∃ x ∈ w.marks, x ≠ e ∧ m.1 = e * x / (e - x) := by
  have hl : ∀ m ∈ w.left, m.1 ≤ 0 := fun m hm => N14_1.left_nonpos hw hm
  intro m hm
  simp only [Word.positiveTarget, List.mem_append, List.mem_map, List.mem_singleton, List.mem_reverse, List.mem_filter,
    decide_eq_true_eq] at hm
  rcases hm with ((⟨a, ha, rfl⟩ | rfl) | ⟨a, ⟨ha, hae⟩, rfl⟩) | ⟨a, ⟨ha, hae⟩, rfl⟩
  · exact Or.inr ⟨a.1, mem_marks (Or.inl ⟨a, ha, rfl⟩), by have := hl a ha; linarith, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a.1, mem_marks (Or.inr ⟨a, ha, rfl⟩), hae.ne', rfl⟩
  · exact Or.inr ⟨a.1, mem_marks (Or.inr ⟨a, ha, rfl⟩), hae.ne, rfl⟩

theorem swap_marks {w : Word} {x : ℝ} (h : x ∈ w.swap.marks) : -x ∈ w.marks := by
  rcases h with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl neg_zero
  · obtain ⟨j, hj⟩ := swap_left w i
    rw [hj, neg_neg]
    exact Or.inr (Or.inr ⟨j, rfl⟩)
  · obtain ⟨j, hj⟩ := swap_right w i
    rw [hj, neg_neg]
    exact Or.inr (Or.inl ⟨j, rfl⟩)

theorem retarget_mark (w : Word) (K : ℝ) {e : ℝ} (hw : w.ordered) (he : e ≠ 0) :
    ∀ m ∈ (w.retarget K e).left ++ (w.retarget K e).right, m.1 = -e ∨ ∃ x ∈ w.marks, x ≠ e ∧ m.1 = e * x / (e - x) := by
  intro m hm
  unfold Word.retarget at hm
  by_cases h : 0 < e
  · rw [ite_eq_left h] at hm
    exact positive_mark w K hw h m hm
  · rw [ite_eq_right h] at hm
    have he' : 0 < -e := neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) he)
    have hm' : ∃ a ∈ (w.swap.positiveTarget K (-e)).left ++ (w.swap.positiveTarget K (-e)).right, m.1 = -a.1 := by
      simp only [Word.swap, List.mem_append, List.mem_map] at hm ⊢
      rcases hm with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
      · exact ⟨a, Or.inl ha, rfl⟩
    obtain ⟨a, ha, e1⟩ := hm'
    rcases positive_mark w.swap K (N15_3.ordered_swap hw) he' a ha with h1 | ⟨x, hx, hxe, h1⟩
    · left; rw [e1, h1, neg_neg]
    · refine Or.inr ⟨-x, swap_marks hx, fun h2 => hxe (by linarith), ?_⟩
      rw [e1, h1]
      have h2 : -e - x ≠ 0 := fun h3 => hxe (by linarith)
      have h3 : e - -x ≠ 0 := fun h4 => h2 (by linarith)
      field_simp
      ring

theorem target_mark {e x : ℝ} (he : e ≠ 0) (hx : x ≠ e) : targetMap e (realPt (e * x / (e - x))) = realPt x := by
  have h1 : e - x ≠ 0 := sub_ne_zero.2 hx.symm
  have h2 : e * x / (e - x) ≠ -e := fun h => by
    rw [div_eq_iff h1] at h
    have : e * e = 0 := by linarith
    exact he (mul_self_eq_zero.1 this)
  rw [target_real h2]
  congr 1
  have h3 : e + e * x / (e - x) = e * e / (e - x) := by field_simp; ring
  rw [h3]
  field_simp

theorem target_neg (e : ℝ) : targetMap e (realPt (-e)) = pole := by
  show (if ((-e : ℝ) : ℂ) = -((e : ℝ) : ℂ) then pole else _) = _
  rw [ite_eq_left (by push_cast; rfl)]

/-- **The marks of the retargeted word.** -/
theorem tgt_mark (w : Word) (K : ℝ) {e : ℝ} (hw : w.ordered) (he : e ≠ 0) {m : ℝ}
    (hm : m ∈ (w.retarget K e).marks) : targetMap e (realPt m) ∈ special w := by
  have h0 : m = 0 ∨ ∃ a ∈ (w.retarget K e).left ++ (w.retarget K e).right, a.1 = m := by
    rcases hm with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, List.mem_append_left _ (List.get_mem _ i), rfl⟩
    · exact Or.inr ⟨_, List.mem_append_right _ (List.get_mem _ i), rfl⟩
  rcases h0 with rfl | ⟨a, ha, rfl⟩
  · rw [target_real (by simpa using he)]
    left; left
    simp [realPt]
  · rcases retarget_mark w K hw he a ha with h1 | ⟨x, hx, hxe, h1⟩
    · rw [h1, target_neg]; left; right; rfl
    · rw [h1, target_mark he hxe]; right; exact ⟨x, hx, rfl⟩

theorem positive_total (w : Word) (K : ℝ) {e : ℝ} (hem : e ∉ w.marks) :
    (w.positiveTarget K e).total .left + (w.positiveTarget K e).total .right = K - 6 := by
  have ht : ∀ (v : Word) (s : Side), v.total s = wt (v.atSide s) (fun _ => True) := fun v s => by
    rw [wt_true (fun _ _ => trivial), N8_3Fin.total_eq_sum]
  rw [ht, ht]
  show wt (w.positiveTarget K e).left _ + wt (w.positiveTarget K e).right _ = _
  rw [wt_new_left, wt_new_right]
  simp only [and_true, ite_true]
  have h1 : wt w.right (fun x => e < x) + wt w.right (fun x => x < e) = w.total .right := by
    rw [ht]
    show _ = wt w.right _
    unfold wt
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have h2 : m.1 ≠ e := fun h => hem (mem_marks (Or.inr ⟨m, hm, h⟩))
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · simp [h3, not_lt.2 h3.le]
    · simp [h3, not_lt.2 h3.le]
  have h2 : wt w.left (fun _ => True) = w.total .left := (ht w .left).symm
  rw [h2]
  unfold Word.balance
  linarith

/-- **The weights of the retargeted word.** -/
theorem tgt_total (w : Word) (K : ℝ) {e : ℝ} (hem : e ∉ w.marks) :
    (w.retarget K e).total .left + (w.retarget K e).total .right = K - 6 := by
  unfold Word.retarget
  by_cases h : 0 < e
  · rw [ite_eq_left h]
    exact positive_total w K hem
  · rw [ite_eq_right h, (N8_2Fin.total_swap _).1, (N8_2Fin.total_swap _).2, add_comm]
    refine positive_total w.swap K fun h1 => hem ?_
    have := swap_marks h1
    rwa [neg_neg] at this

end IGBlueprint.Lib.N51_2Fin
