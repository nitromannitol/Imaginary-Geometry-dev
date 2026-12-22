import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N27_1_StraightReach

/-! 27.1: points of a ball reach its center. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

theorem BallReach {D : Set ℂ} {x y : ℂ} {r : ℝ} (hx : x ∈ ball y r) (hne : x ≠ y)
    (hs : ball y r ⊆ D) :
    simpleReach D x y ∧ simpleReach D y x := by

  have hy : y ∈ ball y r := mem_ball_self (dist_nonneg.trans_lt hx)
  have seg : ∀ p ∈ ball y r, ∀ q ∈ ball y r, ∀ t ∈ Icc (0 : ℝ) 1,
      p + (t : ℂ) * (q-p) ∈ D := by
    intro p hp q hq t ht
    refine hs ?_
    have h := (convex_ball y r) hp hq (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    simp only [Complex.real_smul]
    push_cast
    ring
  exact ⟨StraightReach hne (seg x hx y hy), StraightReach hne.symm (seg y hy x hx)⟩

end IGBlueprint.Lib.N27_1
