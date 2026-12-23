import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.N10_6FinRev
import IGBlueprint.Lib.N14_1Pocket

/-!
# Node 11.2, the step `Off`

The chord of two far marks does not touch the real line up to the marks: there is no force on the open intervals (node
5.1), and a mark with a cumulative above `k / 2 - 4` is not visited (nodes 15.2 and 15.3; here `k / 2 - 4 ≤ -2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_2FinOff

open IGBlueprint IGBlueprint.Lib.N11_2FinDefs

/-- **The step `Off` of 11.2.** -/
theorem off : Off := by
  intro k t r hk hr ht
  have hl : (two r t).legal := N10_6Fin.two_legal ht ht (hr _) (hr _)
  have hrd := N5_2.ready_of_legal hl
  have hav : avoid k ≤ 0 := N14_1.avoid_nonpos hk
  have hcr : ∀ s, crit k < r s := fun s => by
    have := hr s; have := hk.2; unfold crit; linarith
  have cL : ∀ z, (two r t).cum .left z = if t ≤ z then r .left else 0 := N10_6Fin.two_cum_left ht
  have cR : ∀ z, (two r t).cum .right z = if t ≤ z then r .right else 0 := N10_6Fin.two_cum_right ht
  have iL := N5_1Full.n5_1_full k (two r t) .left (Ioo (-t) 0) 0 hk hrd
    ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => by
      show 0 < (-1 : ℝ) * x
      linarith [hx.2], fun x hx => by
      rw [abs_of_neg hx.2, cL, ite_eq_right (by linarith [hx.1])]⟩ hav
  have iR := N5_1Full.n5_1_full k (two r t) .right (Ioo 0 t) 0 hk hrd
    ⟨isOpen_Ioo, isConnected_Ioo ht, fun x hx => by
      show 0 < (1 : ℝ) * x
      linarith [hx.1], fun x hx => by
      rw [abs_of_pos hx.1, cR, ite_eq_right (by linarith [hx.2])]⟩ hav
  have mL := N15_2.novisit_left hk.1 hl.1 ⟨0, Nat.one_pos⟩ (show -t < 0 by linarith)
    (fun x hx _ => hl.2 _ x hx) (by
      show crit k < (two r t).cum .left |-t|
      rw [abs_neg, abs_of_pos ht, cL, ite_eq_left le_rfl]; exact hcr _)
  have mR := N15_3.novisit_right hk.1 hl.1 ⟨0, Nat.one_pos⟩ (show 0 < t from ht)
    (fun x hx _ => hl.2 _ x hx) (by
      show crit k < (two r t).cum .right t
      rw [cR, ite_eq_left le_rfl]; exact hcr _)
  filter_upwards [N6_3.ae_finish_legal hk.1 hl, iL, iR, mL, mR] with X hX a1 a2 a3 a4
  intro s x hx hxt hm
  cases s
  · have hm' : -x ∈ X.realTrace := by
      have e : ctr .left x = ((-x : ℝ) : ℂ) := by
        show ((-1 * x : ℝ) : ℂ) = _
        rw [neg_one_mul]
      rw [e] at hm; exact hm
    rcases hxt.eq_or_lt with rfl | h
    · exact a3 hX hm'
    · exact disjoint_left.1 a1 hm' ⟨by linarith, by linarith⟩
  · have hm' : x ∈ X.realTrace := by
      have e : ctr .right x = ((x : ℝ) : ℂ) := by
        show ((1 * x : ℝ) : ℂ) = _
        rw [one_mul]
      rw [e] at hm; exact hm
    rcases hxt.eq_or_lt with rfl | h
    · exact a4 hX hm'
    · exact disjoint_left.1 a2 hm' ⟨hx, h⟩

end IGBlueprint.Lib.N11_2FinOff
