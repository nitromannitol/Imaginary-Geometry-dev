import IGBlueprint.Lib.N4_1AmbientClockStops

/-! The common chart identifies the two loss times, even when the
loss equals the full closed observation time. -/
set_option autoImplicit false
noncomputable section
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem ambient_common_loss_eq {s a : ℝ≥0 → ℝ≥0} (hs : StrictMono s)
    (hinv : Function.RightInverse a s) {σ η : ℝ≥0} (hη : s σ = η)
    {L M : ℝ≥0∞}
    (halive : ∀ t < σ, (t:ℝ≥0∞) < L ↔ (s t:ℝ≥0∞) < M) :
    s ((min (σ:ℝ≥0∞) L).toNNReal) = (min (η:ℝ≥0∞) M).toNNReal := by
  let l := (min (σ:ℝ≥0∞) L).toNNReal
  let m := (min (η:ℝ≥0∞) M).toNNReal
  have hl : (l:ℝ≥0∞) = min (σ:ℝ≥0∞) L :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
  have hm : (m:ℝ≥0∞) = min (η:ℝ≥0∞) M :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
  have hcut (t : ℝ≥0) : t < l ↔ s t < m := by
    rw [← ENNReal.coe_lt_coe,hl,← ENNReal.coe_lt_coe,hm,lt_min_iff,lt_min_iff,
      ENNReal.coe_lt_coe,ENNReal.coe_lt_coe,← hη,hs.lt_iff_lt]
    exact and_congr_right (halive t)
  change s l = m
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    have := (hcut (a m)).1 ((hs.lt_iff_lt).1 (by rw [hinv]; exact h))
    rw [hinv] at this
    exact (lt_irrefl _ this)
  · exact le_of_not_gt fun h => (lt_irrefl _) ((hcut l).2 h)

end IGBlueprint.Lib.N4_1
