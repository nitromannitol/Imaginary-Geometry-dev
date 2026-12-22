import IGBlueprint.Lib.N27_1_ChooseRational
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity

/-! Node 27.1, pieces 1.02 and 1.04: the rational cut and its position inside the stage. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1

variable {s : ℚ} {i : ℕ} {c : PlaneRay}

theorem rationalCut {O : Window} (hs : c.stoppedAt O) (ha : c.admissibleTo (c.exitTime O))
    (ho : ball (0 : ℂ) (1/2) ⊆ points O)
    (hl : ContinuousOn c.tipLog (Iic (c.exitTime O)) ∧ InjOn c.tipLog (Iic (c.exitTime O)) ∧
      ∀ t ≤ c.exitTime O, Complex.exp (c.tipLog t) = c.η t)
    (hx : ∀ s : ℚ, (s : ℝ) ≤ c.exitTime O → c.X s ∈ Ioo 0 fullTurn) :
    ∃ s : ℚ, rationalAccess c s :=
  ChooseRational hs ha ho hl hx

theorem cutInside (hs : c.stoppedAt (exhauster WallU i))
    (ha : c.admissibleTo (c.exitTime (exhauster WallU i)))
    (ho : ball (0 : ℂ) (1/2) ⊆ points (exhauster WallU i)) (h : rationalAccess c s) :
    (s : ℝ) < c.exitTime (exhauster WallU i) ∧
    (∀ t, (c.absolute s).η t ∈ points (exhauster WallU i)) ∧
    IsCompact ((c.absolute s).trace s) ∧
    (c.absolute s).trace s ⊆ closedBall 0 (1/2) := by
  obtain ⟨hTO, _, hfirst⟩ := CircleStop hs ha ho
  have hsT : (s : ℝ) < c.exitTime tipBall := h.1
  have hn : ∀ u ≤ (s : ℝ), ‖c.η u‖ < 1/2 := fun u hu => hfirst u (lt_of_le_of_lt hu hsT)
  have hc : Continuous c.η := (N22_1.continuous_stopped_plane hs ha).1.2
  have he : (c.absolute s).trace s = c.trace s := by
    show insert 0 ((c.η ∘ min (s : ℝ)) '' Iic (s : ℝ)) = insert 0 (c.η '' Iic (s : ℝ))
    congr 1
    exact image_congr fun u hu => congrArg c.η (min_eq_right hu)
  refine ⟨lt_of_lt_of_le hsT hTO, fun t => ?_, ?_, ?_⟩
  · exact ho (mem_ball_zero_iff.2 (hn _ (min_le_left _ _)))
  · rw [he]; exact N25_1.isCompact_trace_of_cont hc ha.1.1 s
  · rw [he]
    refine insert_subset (mem_closedBall_self (by norm_num)) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact mem_closedBall_zero_iff.2 (hn u hu).le

end IGBlueprint.Lib.N27_1.Q025
