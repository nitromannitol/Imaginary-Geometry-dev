import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity

/-! Node 27.1, card 65: one stage of the exhaustion contains the disc. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem WallStage (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) :
    ∃ i, ball (0 : ℂ) (1/2) ⊆ points (exhauster (around hWin Complex.I) i) := by
  have hex := exhausts_exhauster h22 (flow_good' hk) (properData_aroundI (e.sign * lam k))
  have hsub : closedBall (0:ℂ) (1/2) ⊆ ⋃ i, points (exhauster (around hWin Complex.I) i) := by
    rw [hex.2]
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    refine mem_aroundI.2 ?_
    have := (abs_le.1 ((Complex.abs_im_le_norm w).trans hw)).1
    linarith
  obtain ⟨i, hi⟩ := (isCompact_closedBall (0:ℂ) (1/2)).elim_directed_cover _
    (fun i => (exhauster (around hWin Complex.I) i).isOpen) hsub
    (N25_1.points_mono_of_exhausts hex).directed_le
  exact ⟨i, ball_subset_closedBall.trans hi⟩

end IGBlueprint.Lib.N27_1
