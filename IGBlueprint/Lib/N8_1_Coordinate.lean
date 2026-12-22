import IGBlueprint.Lib.N8_1_Types

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! Unsplit marks move by one common coordinate (8.1, card 05). -/

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint InteractingSLE IGBlueprint.Lib

theorem position_eq_getElem (w : Word) (s : Side) {i : ℕ} (h : i < (w.atSide s).length) :
    position w s i = ((w.atSide s)[i]).1 := by
  simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem position_eq_zero_of_length_le (w : Word) (s : Side) {i : ℕ}
    (h : (w.atSide s).length ≤ i) : position w s i = 0 := by
  have hnone : (w.atSide s)[i]? = none := List.getElem?_eq_none h
  simp [position, List.getD_eq_getElem?_getD, hnone]

theorem position_left_nonpos {w : Word} (hw : w.ordered) (i : ℕ) : position w .left i ≤ 0 := by
  by_cases h : i < (w.atSide .left).length
  · rw [position_eq_getElem w .left h]; exact hw.2.1 ⟨i, h⟩
  · rw [position_eq_zero_of_length_le w .left (not_lt.1 h)]

theorem position_right_nonneg {w : Word} (hw : w.ordered) (i : ℕ) : 0 ≤ position w .right i := by
  by_cases h : i < (w.atSide .right).length
  · rw [position_eq_getElem w .right h]; exact hw.2.2.2 ⟨i, h⟩
  · rw [position_eq_zero_of_length_le w .right (not_lt.1 h)]

/-- All indices at an unsplit nonzero mark move together, on the same side of zero. -/
theorem moving_unsplit_coord {w : Word} {v : ℕ → Word} (hm : Moving w v)
    {x : ℝ} (hx0 : x ≠ 0) (hxm : x ∈ w.marks) (hns : ¬ SplitAt w v x) :
    ∃ (f : ℕ → ℝ), Tendsto f atTop (𝓝 x) ∧ (∀ n, 0 < f n / x) ∧
      ∀ n s i, position w s i = x → position (v n) s i = f n := by
  have hex : ∃ s i, position w s i = x := by
    rcases hxm with h | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd h hx0
    · exact ⟨.left, i.val, position_eq_getElem w .left i.2⟩
    · exact ⟨.right, j.val, position_eq_getElem w .right j.2⟩
  obtain ⟨s₀, i₀, hpos0⟩ := hex
  refine ⟨fun n => position (v n) s₀ i₀, hpos0 ▸ hm.2.2.2.2 s₀ i₀, fun n => ?_, fun n s i hpos => ?_⟩
  · have hne0 : position (v n) s₀ i₀ ≠ 0 := fun h => hx0 (hpos0 ▸ (hm.2.2.2.1 n s₀ i₀).2 h)
    cases s₀
    · exact div_pos_of_neg_of_neg
        (lt_of_le_of_ne (position_left_nonpos (hm.2.1 n).1 i₀) hne0)
        (lt_of_le_of_ne (hpos0 ▸ position_left_nonpos hm.1.1 i₀) hx0)
    · exact div_pos
        (lt_of_le_of_ne (position_right_nonneg (hm.2.1 n).1 i₀) hne0.symm)
        (lt_of_le_of_ne (hpos0 ▸ position_right_nonneg hm.1.1 i₀) hx0.symm)
  · have hs : s = s₀ := by
      cases s <;> cases s₀
      · rfl
      · exact absurd (le_antisymm (hpos ▸ position_left_nonpos hm.1.1 i)
          (hpos0 ▸ position_right_nonneg hm.1.1 i₀)) hx0
      · exact absurd (le_antisymm (hpos0 ▸ position_left_nonpos hm.1.1 i₀)
          (hpos ▸ position_right_nonneg hm.1.1 i)) hx0
      · rfl
    subst hs
    by_contra hne
    exact hns ⟨hx0, s, i, i₀, hpos, hpos0, n, hne⟩

end IGBlueprint.Lib.N8_1StageAlign
