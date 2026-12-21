import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N14_1Cum

/-!
# 8.2: boundary height readings, free of `IGBlueprint.S08`

The 8.2 root body lives in `IGBlueprint.S08`, so nothing it imports may reach `S08`. The published
readings `N14_1.heights_of_unmarked_cum` (`N14_1OpeningMatch`) and
`N42_1ConnectorRead.heights_side`, `N42_1ConnectorRead.atNewRoot_heights` reach `S08` through
`N7_1 → S03 → … → S10Last → S08`. This module restates them over `S08`-free imports
(`N42_1Connector`, `N14_1Cum`). It is for import hygiene only: statements and proofs are those of the
published modules, and the qualified names differ.
-/

set_option autoImplicit false
noncomputable section

open Set InteractingSLE
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N8_2Heights
open IGBlueprint IGBlueprint.Lib

/-- As `N6_4Bank.mem_marks_left`. -/
theorem mem_marks_left (w : Word) (i : Fin w.left.length) : w.xL i ∈ w.marks :=
  mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)

/-- As `N14_1.heights_of_unmarked_cum`. -/
theorem heights_of_unmarked_cum {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    w.heights k x = if x < 0 then -lam k*(1+w.cum .left |x|)
      else lam k*(1+w.cum .right |x|) := by
  rw [N7_1H.heights_eq]
  by_cases h : x < 0
  · rw [if_pos h,if_pos h,abs_of_neg h,N14_1.cum_list']
    change -(Real.pi/Real.sqrt k)*(1+(w.left.map fun m => if x < m.1 then m.2 else 0).sum) =
      -lam k*(1+(w.left.map fun m => if |m.1| ≤ -x then m.2 else 0).sum)
    have he : (w.left.map fun m => if x < m.1 then m.2 else 0) =
        w.left.map fun m => if |m.1| ≤ -x then m.2 else 0 := by
      refine List.map_congr_left fun m hm => ?_
      have hm0 := N14_1.left_nonpos hw hm
      have hne : m.1 ≠ x := by
        intro he
        obtain ⟨i,hi⟩ := List.mem_iff_get.1 hm
        exact hx (he ▸ (hi ▸ mem_marks_left w i))
      rw [abs_of_nonpos hm0]
      have hiff : x < m.1 ↔ -m.1 ≤ -x := by
        constructor
        · intro h'
          linarith
        · intro h'
          exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
      exact if_congr hiff rfl rfl
    rw [he]
    rfl
  · rw [if_neg h,if_neg h,abs_of_nonneg (le_of_not_gt h),N14_1.cum_list']
    change (Real.pi/Real.sqrt k)*(1+(w.right.map fun m => if m.1 ≤ x then m.2 else 0).sum) =
      lam k*(1+(w.right.map fun m => if |m.1| ≤ x then m.2 else 0).sum)
    have he : (w.right.map fun m => if m.1 ≤ x then m.2 else 0) =
        w.right.map fun m => if |m.1| ≤ x then m.2 else 0 :=
      List.map_congr_left fun m hm => by rw [abs_of_nonneg (N14_1.right_nonneg hw hm)]
    rw [he]
    rfl

/-- As `N42_1ConnectorRead.heights_side`. -/
theorem heights_side {w : Word} (hw : w.ordered) (k : ℝ) {s : Side} {x : ℝ}
    (hs : x ∈ s.ray) (hx : x ∉ w.marks) :
    w.heights k x = s.sign * lam k * (1+w.cum s |x|) := by
  rw [heights_of_unmarked_cum hw k hx]
  cases s with
  | left =>
    have h : x < 0 := by simpa [Side.ray,Side.sign] using hs
    rw [if_pos h]
    simp [Side.sign]
  | right =>
    have h : 0 < x := by simpa [Side.ray,Side.sign] using hs
    rw [if_neg (not_lt.2 h.le)]
    simp [Side.sign]

/-- As `N42_1ConnectorRead.atNewRoot_heights`. -/
theorem atNewRoot_heights {k : ℝ} (hk : 0 < k) (w : Word) (x y : ℝ)
    (hx : x ≠ 0) (hm : x+y ∉ w.marks) : (w.atNewRoot k y).heights k x = w.heights k (x+y) := by
  let b := N7_1H.stepsOf k w
  have hb : b.valid := N7_1H.stepsOf_valid k w
  have he : w.atNewRoot k y = b.word k y 0 := by
    unfold Word.atNewRoot b N7_1H.stepsOf
    rw [N42_1Connector.breaks_eq_marksF]
  have hn : x+y ∉ b.changes := by
    change x+y ∉ (N7_1H.marksF w : Set ℝ)
    rwa [N7_1H.coe_marksF]
  rw [he,N42_1WordField.word_heights,
    Exist.forceBoundaryData_flowLine_seed hk hb y 0 hx hn,zero_mul,add_zero]
  rfl

end IGBlueprint.Lib.N8_2Heights
