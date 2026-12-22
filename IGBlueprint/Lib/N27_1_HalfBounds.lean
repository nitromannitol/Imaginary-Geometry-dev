import IGBlueprint.Lib.N27_1TipCut

/-! Node 27.1, card 52: bounds on the closed disc of radius 1/2 about `i`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem HalfBounds {z : ℂ} (hz : z ∈ closedBall Complex.I (1/2)) :
    -1/2 ≤ z.re ∧ z.re ≤ 1/2 ∧ 1/2 ≤ z.im ∧ z.im ≤ 3/2 := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
  simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im] at h1 h2
  exact ⟨by linarith [h1.1], h1.2, by linarith [h2.1], by linarith [h2.2]⟩

end IGBlueprint.Lib.N27_1
