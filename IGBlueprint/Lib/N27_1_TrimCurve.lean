import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor

/-! 27.1: a simple curve restricted to a parameter interval. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

def simpleReach (D : Set ℂ) (x y : ℂ) : Prop :=
  ∃ c : Curve, c.Simple ∧ c.start = pt x ∧ c.finish = pt y ∧ c.trace ⊆ pt '' D

theorem TrimCurve {c : Curve} (hc : c.Simple) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    ∃ a : Curve, a.Simple ∧ a.start = c.run s ∧ a.finish = c.run t ∧
      a.trace = c.run '' Icc s t ∧ a.trace ⊆ c.trace := by

  obtain ⟨a, ha, h0, h1, htr⟩ := N59_2.exists_curve_of_parametric_arc (w := c.run) hst
    (N17_2Window.continuous_run c).continuousOn (hc.mono (Icc_subset_Icc hs ht))
  refine ⟨a, ha, h0, h1, htr, ?_⟩
  rw [htr]
  exact image_mono (Icc_subset_Icc hs ht)

end IGBlueprint.Lib.N27_1
