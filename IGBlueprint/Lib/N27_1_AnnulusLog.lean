import IGBlueprint.Lib.N27_1_LiftAnalytic
import IGBlueprint.Lib.N27_1_MeanAnnulus
import IGBlueprint.Lib.ArcTurn

/-! Node 27.1, card 181. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem AnnulusLog {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {B : ℂ → ℂ} {d : ℂ → ℝ}
    (hb : ContinuousOn B (closedBall (0 : ℂ) 1 \ ball 0 r))
    (hd : DifferentiableOn ℂ B (ball (0 : ℂ) 1 \ closedBall 0 r))
    (hc : ContinuousOn d (closedBall (0 : ℂ) 1 \ ball 0 r))
    (ha : ∀ z ∈ (closedBall (0 : ℂ) 1 \ ball 0 r), ArgOf (d z) (B z)) :
    Real.circleAverage d 0 1 = Real.circleAverage d 0 r := by
  set F : ℂ → ℂ := fun z => (Real.log ‖B z‖ : ℂ) + (d z : ℂ) * Complex.I with hF
  have hn : ∀ z ∈ closedBall (0 : ℂ) 1 \ ball 0 r, B z ≠ 0 := fun z hz => (ha z hz).1
  have hFc : ContinuousOn F (closedBall (0 : ℂ) 1 \ ball 0 r) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hb.norm.log fun z hz => norm_ne_zero_iff.2 (hn z hz))).add
      ((Complex.continuous_ofReal.comp_continuousOn hc).mul continuousOn_const)
  have hexp : ∀ z ∈ closedBall (0 : ℂ) 1 \ ball 0 r, Complex.exp (F z) = B z := by
    intro z hz
    simp only [hF]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hn z hz))]
    exact (ha z hz).2.symm
  have hO : IsOpen (ball (0 : ℂ) 1 \ closedBall 0 r) := isOpen_ball.sdiff isClosed_closedBall
  have hsub : ball (0 : ℂ) 1 \ closedBall 0 r ⊆ closedBall 0 1 \ ball 0 r :=
    fun z hz => ⟨ball_subset_closedBall hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  have hFd : DifferentiableOn ℂ F (ball (0 : ℂ) 1 \ closedBall 0 r) := by
    intro z hz
    refine (LiftAnalytic ((hFc.mono hsub).continuousAt (hO.mem_nhds hz)) ?_).differentiableWithinAt
    refine (hd.differentiableAt (hO.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hz] with w hw
    exact hexp w (hsub hw)
  have h := MeanAnnulus hr hr1 hFc hFd
  have him : (fun z => (F z).im) = d := funext fun z => by simp [hF]
  rwa [him] at h

end IGBlueprint.Lib.N27_1
