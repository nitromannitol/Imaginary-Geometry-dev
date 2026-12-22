import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity

/-! Node 27.1, card 60: the first exit from the disc of radius 1/2. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

/-- The disc whose first exit is the stopping time. -/
def tipBall : Window := win (ball (0 : ℂ) (1/2))

/-- The prefix trace up to the first exit of the disc, moved into the half plane. -/
def tipSet (a : PlaneRay) : Set ℂ :=
  (fun z : ℂ => z + Complex.I) '' a.trace (a.exitTime tipBall)

/-- The tip of `tipSet`. -/
def tipPoint (a : PlaneRay) : ℂ := a.η (a.exitTime tipBall) + Complex.I

theorem points_tipBall : points tipBall = ball (0 : ℂ) (1/2) := isOpen_ball.interior_eq

theorem CircleStop {O : Window} {a : PlaneRay} (hs : a.stoppedAt O)
    (ha : a.admissibleTo (a.exitTime O)) (ho : ball (0 : ℂ) (1/2) ⊆ points O) :
    a.exitTime tipBall ≤ a.exitTime O ∧ dist (tipPoint a) Complex.I = 1/2 ∧
    (∀ t < a.exitTime tipBall, ‖a.η t‖ < 1/2) := by
  have hc : Continuous a.η := (N22_1.continuous_stopped_plane hs ha).1.2
  have h0 : Tendsto a.η atBot (𝓝 0) := ha.1.1
  have hOhit : a.η (a.exitTime O) ∉ points O := hs.1
  have hhit : a.η (a.exitTime O) ∉ points tipBall := fun h => by
    rw [points_tipBall] at h
    exact hOhit (ho h)
  have h0m : (0:ℂ) ∈ points tipBall := by
    rw [points_tipBall]
    exact mem_ball_self (by norm_num)
  obtain ⟨hout, hin, hle⟩ := N25_1.exitTime_spec_of_hit h0m hc h0 ⟨_, hhit⟩
  have hin' : ∀ t < a.exitTime tipBall, ‖a.η t‖ < 1/2 := by
    intro t ht
    have := hin t ht
    rwa [points_tipBall, mem_ball_zero_iff] at this
  refine ⟨hle _ hhit, ?_, hin'⟩
  have h1 : ‖a.η (a.exitTime tipBall)‖ ≤ 1/2 := by
    have hcl : IsClosed {t : ℝ | ‖a.η t‖ ≤ 1/2} := isClosed_le hc.norm continuous_const
    have hsub : closure (Iio (a.exitTime tipBall)) ⊆ {t : ℝ | ‖a.η t‖ ≤ 1/2} :=
      closure_minimal (fun t ht => (hin' t ht).le) hcl
    rw [closure_Iio] at hsub
    exact hsub self_mem_Iic
  have h2 : 1/2 ≤ ‖a.η (a.exitTime tipBall)‖ := by
    rw [points_tipBall, mem_ball_zero_iff, not_lt] at hout
    exact hout
  rw [tipPoint, dist_eq_norm, add_sub_cancel_right]
  exact le_antisymm h1 h2

end IGBlueprint.Lib.N27_1
