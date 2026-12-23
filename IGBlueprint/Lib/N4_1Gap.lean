import IGBlueprint.Lib.N4_1GapHigh

/-! # Node 4.1, fact 6: the gap of the active means is linear at the boundary

`main` proves `N4_1Parts.GapBound`. A point of the middle cap at a height bounded below is handled
by boundedness (`Pair.high`). A low point is over the seen interval (`Pair.side`), where the two
active means are compared through the transition map (`Pair.collar_uniform`). -/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

/-- **Fact 6 of node 4.1.** -/
theorem main : GapBound := by
  intro q N A B l r K hq hN hA hB hAB hout hmk a b S s f ha hb hC
  have P : Pair N A B l r K a b S s f := ⟨hN, hA, hB, hout, ha, hb, hC⟩
  obtain ⟨ε, hε, C, hcol⟩ := P.collar_uniform hq hAB hmk
  obtain ⟨c, hc, hside⟩ := P.side
  have hd : 0 < min ε c := lt_min hε hc
  obtain ⟨M, hM⟩ := P.high hAB hd
  refine ⟨max C (|M| / min ε c), fun t ht z hz hK => ?_⟩
  have hzA : z ∈ alivePts N A a t := ⟨middle_subset_outer hN hz, hK⟩
  have h0 := (flow_im_pos hA P.wa hzA).2
  rw [meanGap, ite_eq_right hK]
  rcases le_or_gt (min ε c) (a.toDrive.centered t (localCoord A.embed z)).im with h | h
  · refine (hM t ht z hz hK h).trans (((le_abs_self M).trans ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · refine (hcol t ht z hzA ?_ (h.le.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
    by_contra hre
    exact absurd (hside t ht z hz hK hre) (not_le.2 (h.trans_le (min_le_right _ _)))

end IGBlueprint.Lib.N4_1Gap
