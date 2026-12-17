import IGBlueprint.Lib.N14_1Pair

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- Every member of the common-field stack is the path of its own word with the prescribed
shift of the original field. -/
theorem pathOf_stack {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {n : ℕ} (i : Fin n) :
    let P := (w.more 0 (2 * (n - 1 : ℕ))).field k
    PathOf k (w.stack i) P (fun h => shift h (-2 * i.val * lam k))
      (fun h => stackGraph k w h i) := by
  intro P
  have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  have hword : w.stack i = w.more (0 + 2 * i.val) (2 * (n - 1 : ℕ) - 2 * i.val) := by
    simp [Word.stack, Nat.cast_sub hi, mul_sub]
  have hfield := N14_1.field_more_transfer k w 0 (2 * (n - 1 : ℕ)) (2 * i.val)
  unfold stackGraph
  refine N14_1.pathOf_graphPath hk (N14_1.ordered_more' hw _ _)
    ⟨(N14_1.measurable_shift_c _).aemeasurable, ?_⟩
  change P.map (fun h => shift h (-2 * i.val * lam k)) = (w.stack i).field k
  rw [hword, hfield]
  simp [P, neg_mul]

end IGBlueprint.Lib.N14_4
