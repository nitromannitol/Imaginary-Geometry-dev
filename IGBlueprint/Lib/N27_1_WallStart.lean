import IGBlueprint.Lib.N27_1_WallOrder
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 204: heights of the wall word next to the launch point. -/
theorem WallStart {e : Side} {y k : ℝ} (hy : y ∈ e.ray) {t : ℝ} (ht : t ≠ 0) (hs : |t| < |y|/2) :
    t ∉ (wallWord k e y).marks ∧
      (wallWord k e y).heights k t = if t < 0 then -lam k else lam k := by
  refine ⟨?_, ?_⟩
  · rw [(WallOrder (k := k) hy).2]
    rintro (h | h)
    · exact ht h
    · have h' : t = y/2 := h
      rw [h', abs_div, abs_two] at hs
      exact lt_irrefl _ hs
  · cases e
    · have hy' := wallPoint_neg hy
      rw [abs_of_neg hy'] at hs
      rw [wallWord_left]
      simp only [Word.heights, InteractingSLE.forceBoundaryData]
      split_ifs with h0
      · rw [abs_of_neg h0] at hs
        rw [Finset.sum_eq_zero, add_zero, mul_one]
        · rfl
        intro i hi
        have hm := (Finset.mem_filter.1 hi).2
        fin_cases i
        change t < y/2 at hm
        linarith
      · rw [Finset.sum_eq_zero, add_zero, mul_one]
        · rfl
        intro i _
        exact Fin.elim0 i
    · have hy' := wallPoint_pos hy
      rw [abs_of_pos hy'] at hs
      rw [wallWord_right]
      simp only [Word.heights, InteractingSLE.forceBoundaryData]
      split_ifs with h0
      · rw [Finset.sum_eq_zero, add_zero, mul_one]
        · rfl
        intro i _
        exact Fin.elim0 i
      · rw [abs_of_nonneg (not_lt.1 h0)] at hs
        rw [Finset.sum_eq_zero, add_zero, mul_one]
        · rfl
        intro i hi
        have hm := (Finset.mem_filter.1 hi).2
        fin_cases i
        change y/2 ≤ t at hm
        linarith

end IGBlueprint.Lib.N27_1
