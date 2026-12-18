import IGBlueprint.Chordal

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- A legal word has no continuation threshold at time zero. -/
theorem ready_of_legal {w : Word} (hw : w.legal) : w.ready := by
  refine ⟨hw.1, ?_⟩
  rintro (h | h)
  · refine absurd h (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (hw.2 .left 0 le_rfl) ?_
    show (∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ 0 then (w.left.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xL i = 0
    · have ha : |(w.left.get i).1| ≤ 0 := by
        show |w.xL i| ≤ 0
        rw [hi, abs_zero]
      exact (if_pos ha).trans (if_pos hi).symm
    · have ha : ¬ |(w.left.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (if_neg ha).trans (if_neg hi).symm
  · refine absurd h (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (hw.2 .right 0 le_rfl) ?_
    show (∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ 0 then (w.right.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xR i = 0
    · have ha : |(w.right.get i).1| ≤ 0 := by
        show |w.xR i| ≤ 0
        rw [hi, abs_zero]
      exact (if_pos ha).trans (if_pos hi).symm
    · have ha : ¬ |(w.right.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (if_neg ha).trans (if_neg hi).symm


end IGBlueprint.Lib.N5_2
