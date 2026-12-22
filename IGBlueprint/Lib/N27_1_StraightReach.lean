import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N27_1_TrimCurve

/-! 27.1: a straight segment in the domain gives simple reach. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

theorem StraightReach {D : Set ℂ} {x y : ℂ} (hne : x ≠ y)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, x + (t : ℂ) * (y-x) ∈ D) :
    simpleReach D x y := by

  have hc : Continuous fun t : ℝ => pt (x + (t : ℂ) * (y-x)) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have hi : InjOn (fun t : ℝ => pt (x + (t : ℂ) * (y-x))) (Icc 0 1) := by
    intro s _ t _ h
    have h1 : x + (s : ℂ) * (y-x) = x + (t : ℂ) * (y-x) := OnePoint.coe_injective h
    have h2 := mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (add_left_cancel h1)
    exact_mod_cast h2
  obtain ⟨c, hcs, h0, h1, htr⟩ :=
    N59_2.exists_curve_of_parametric_arc zero_lt_one hc.continuousOn hi
  refine ⟨c, hcs, ?_, ?_, ?_⟩
  · rw [h0]
    simp
  · rw [h1]
    simp
  · rw [htr]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hm t ht, rfl⟩

end IGBlueprint.Lib.N27_1
