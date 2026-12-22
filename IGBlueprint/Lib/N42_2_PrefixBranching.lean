import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N42_2_Move
/-!
# Node 42.2: a change of target keeps a branching word branching
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N42_2
open IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N35_3

theorem positive_branching422 {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {e : ℝ}
    (he : 0 < e) : (w.positiveTarget K e).branching K := by
  refine ⟨N35_3.positive_legal hK hw he, fun s r hr => ?_⟩
  rw [cum_wt]
  cases s with
  | right =>
    change wt (w.positiveTarget K e).right _ < K - 4
    rw [wt_new_right]
    refine (wt_right hK hw _ fun x y hx hxy hy => ?_).2
    have h1 : x < e := hxy.trans_lt hy.1
    refine ⟨h1, ?_⟩
    have h2 := mob_right he hx h1
    have h3 := mob_mono hxy (mul_pos (by linarith : 0 < e-x) (by linarith [hy.1] : 0 < e-y))
    rw [abs_of_nonneg h2]
    exact h3.trans ((le_abs_self _).trans hy.2)
  | left =>
    change wt (w.positiveTarget K e).left _ < K - 4
    rw [wt_new_left]
    rcases lt_or_ge r e with hre | hre
    · have h1 : ¬|(-e)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact not_le.2 hre
      have h2 : wt w.right (fun x => e < x ∧ |mob e x| ≤ r) = 0 := wt_false fun m _ hm => by
        have h3 := mob_tail he hm.1
        have h4 := neg_le_abs (mob e m.1)
        linarith [hm.2]
      rw [ite_no h1, h2, add_zero, add_zero]
      refine (wt_left hK hw _ fun x y hx hyx hy => ?_).2
      have h3 := mob_mono hyx (mul_pos (by linarith : 0 < e-y) (by linarith : 0 < e-x))
      have h4 := (mob_left he hx).2
      have h5 := neg_le_abs (mob e y)
      rw [abs_of_nonpos h4]
      linarith
    · have h1 : |(-e)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact hre
      have h2 : wt w.left (fun x => |mob e x| ≤ r) = w.total .left := by
        rw [N7_1H.total_eq]
        refine wt_true fun m hm => ?_
        have h3 := mob_left he (N14_1.left_nonpos hw.1.1 hm)
        rw [abs_of_nonpos h3.2]
        linarith [h3.1]
      have h3 := wt_not w.right (fun x => e < x ∧ |mob e x| ≤ r)
      have h4 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
      have h5 := (wt_right hK hw (fun x => ¬(e < x ∧ |mob e x| ≤ r)) fun x y _ hxy hy hx => by
        have h6 : e < y := hx.1.trans_le hxy
        refine hy ⟨h6, ?_⟩
        have h7 := mob_mono hxy
          (mul_pos_of_neg_of_neg (by linarith [hx.1] : e-x < 0) (by linarith : e-y < 0))
        have h8 := mob_tail he h6
        have h9 := neg_le_abs (mob e x)
        rw [abs_of_nonpos (by linarith : mob e y ≤ 0)]
        linarith [hx.2]).1
      rw [ite_yes h1, h2]
      have h6 : w.balance K = K-6-w.total .left-w.total .right := rfl
      rw [h6]
      linarith

theorem negative_branching422 {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {e : ℝ}
    (he : 0 < e) : (w.swap.positiveTarget K e).swap.branching K :=
  branching_swap (positive_branching422 hK (branching_swap hw) he)

/-- A change of target keeps a branching word branching. -/
theorem branching_retarget422 {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {r : ℝ}
    (hr : r ≠ 0) : (w.retarget K r).branching K := by
  unfold Word.retarget
  split_ifs with h
  · exact positive_branching422 hK hw h
  · exact negative_branching422 hK hw (by
      rcases lt_or_gt_of_ne hr with h' | h'
      · linarith
      · exact absurd h' h)

end IGBlueprint.Lib.N42_2
