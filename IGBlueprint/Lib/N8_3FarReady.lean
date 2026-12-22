import IGBlueprint.S08Data
import IGBlueprint.Lib.N8_2Up
import IGBlueprint.Lib.N14_1Avoid

/-!
# Node 8.3, piece P0: the words with the far mark are legal starting words
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib.N8_2Up

theorem farWord_ready (w : Word) (v : ℕ → Word) (L : ℕ → ℝ) (hm : Moving w v)
    (hb : ∀ n, Beyond (v n) (L n)) : ∀ n, ((v n).lastLeft (L n)).ready := by
  intro n
  have hL : 0 < L n := by simpa using hb n 0 (Set.mem_insert _ _)
  refine ready_farLeft (hm.2.1 n) (fun p hp => ?_) (neg_lt_zero.2 hL)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact (abs_lt.1 (hb n _ (N14_1.mem_marks_left (v n) ⟨i, hi⟩))).1.le

end IGBlueprint.Lib.N8_3
