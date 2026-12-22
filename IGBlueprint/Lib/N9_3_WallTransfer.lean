import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N9_3_WallLevels

set_option autoImplicit false

/-! 9.3/34. A wall bound depends only on the bottom value and the increments. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib

theorem WallTransfer {u : Wall} (hu : u.valid) {v : Wall} (hv : v.valid)
    (hl : v.steps.length = u.steps.length)
    (h0 : v.bottom = u.bottom) (hd : ∀ i, v.diff i = u.diff (Fin.cast hl i))
    {n : ℕ} {B : ℝ} (hb : u.bounded n B) :
    v.bounded n B := by
  refine ⟨hl.trans_le hb.1, fun r _ => ?_⟩
  rcases val_at_max hv r with h | ⟨i, _, e⟩
  · rw [N7_2Algebra.Wall.val_of_lt_pos h, h0,
      ← N7_2Algebra.Wall.val_of_lt_pos (u := u) (r := 0) fun i => hu.2 i]
    exact hb.2 0 le_rfl
  · have e2 : v.val (v.pos i) = u.val (u.pos (Fin.cast hl i)) := by
      rw [N7_2Algebra.Wall.val_pos_eq_sum_le hv, N7_2Algebra.Wall.val_pos_eq_sum_le hu, h0]
      congr 1
      refine Fintype.sum_equiv (finCongr hl) _ _ fun j => ?_
      exact if_congr Iff.rfl (hd j) rfl
    rw [e, e2]
    exact hb.2 _ (hu.2 _).le

end IGBlueprint.Lib.N9_3
