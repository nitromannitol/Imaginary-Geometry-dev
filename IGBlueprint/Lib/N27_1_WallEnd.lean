import IGBlueprint.Lib.N27_1_WallOrder
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 205: the wall word next to the receiving point. -/
theorem WallEnd {e : Side} {y k : ℝ} (hy : y ∈ e.ray) (hk : flowing k) {t : ℝ} (ht : |t-y| < |y|/2) :
    t ∈ e.ray ∧ t ∉ (wallWord k e y).marks ∧
      (wallWord k e y).cum e |t| = k-4 ∧
      (wallWord k e y).heights k t = e.sign * (lam k - period k) := by
  have hlam := N27_1.lam_one_add_wall hk.1
  cases e
  · have hy' := wallPoint_neg hy
    rw [abs_of_neg hy', abs_lt] at ht
    have h1 : t < y/2 := by linarith [ht.2]
    have h0 : t < 0 := by linarith
    refine ⟨by simp [Side.ray, Side.sign, h0], ?_, ?_, ?_⟩
    · rw [(WallOrder (k := k) hy).2]
      rintro (h | h)
      · exact h0.ne h
      · exact h1.ne h
    · have hc : |y/2| ≤ |t| := by
        rw [abs_of_neg (by linarith : y/2 < 0), abs_of_neg h0]
        linarith
      rw [wallWord_left]
      show (∑ i : Fin [(y/2,k-4)].length,
        (fun p : ℝ × ℝ => if |p.1| ≤ |t| then p.2 else 0) ([(y/2,k-4)].get i)) = k-4
      rw [wallSum (y/2,k-4) (fun p : ℝ × ℝ => if |p.1| ≤ |t| then p.2 else 0)]
      exact if_pos hc
    · rw [wallWord_left]
      simp only [Word.heights, InteractingSLE.forceBoundaryData, if_pos h0, Finset.sum_filter]
      show -(lam k) * (1 + ∑ i : Fin [(y/2,k-4)].length,
        (fun p : ℝ × ℝ => if t < p.1 then p.2 else 0) ([(y/2,k-4)].get i)) = -1 * (lam k - period k)
      rw [wallSum (y/2,k-4) (fun p : ℝ × ℝ => if t < p.1 then p.2 else 0)]
      simp only [if_pos h1]
      rw [← hlam]
      ring
  · have hy' := wallPoint_pos hy
    rw [abs_of_pos hy', abs_lt] at ht
    have h1 : y/2 < t := by linarith [ht.1]
    have h0 : 0 < t := by linarith
    refine ⟨by simp [Side.ray, Side.sign, h0], ?_, ?_, ?_⟩
    · rw [(WallOrder (k := k) hy).2]
      rintro (h | h)
      · exact h0.ne' h
      · exact h1.ne' h
    · have hc : |y/2| ≤ |t| := by
        rw [abs_of_pos (by linarith : 0 < y/2), abs_of_pos h0]
        linarith
      rw [wallWord_right]
      show (∑ i : Fin [(y/2,k-4)].length,
        (fun p : ℝ × ℝ => if |p.1| ≤ |t| then p.2 else 0) ([(y/2,k-4)].get i)) = k-4
      rw [wallSum (y/2,k-4) (fun p : ℝ × ℝ => if |p.1| ≤ |t| then p.2 else 0)]
      exact if_pos hc
    · rw [wallWord_right]
      simp only [Word.heights, InteractingSLE.forceBoundaryData, if_neg (not_lt.2 h0.le), Finset.sum_filter]
      show lam k * (1 + ∑ i : Fin [(y/2,k-4)].length,
        (fun p : ℝ × ℝ => if p.1 ≤ t then p.2 else 0) ([(y/2,k-4)].get i)) = 1 * (lam k - period k)
      rw [wallSum (y/2,k-4) (fun p : ℝ × ℝ => if p.1 ≤ t then p.2 else 0)]
      simp only [if_pos h1.le]
      rw [hlam, one_mul]

end IGBlueprint.Lib.N27_1
