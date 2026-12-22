import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_OneTurn
import IGBlueprint.Lib.N27_1_ShiftLift

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem Calibrate {a : Passage} {T l r : ℝ} {f : Flattening} (h : arcStrip a f T l r)
    {K : Set ℂ} {g : ℂ → ℂ} {e : Side} {J : Set ℝ} {p : ℝ → ℝ} {L : ℂ → ℂ → ℝ}
    (hl : PairLift K g L)
    (hj : ∀ x ∈ J, (x : ℂ) ∈ K)
    (hp : ∀ x ∈ J, p x ∈ Ioo l r ∧ a.pos (p x) = g x)
    (ho : ∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y)) (hc : ContinuousOn p J)
    (hv : Convex ℝ J) :
    ∃ L₀ : ℂ → ℂ → ℝ, PairLift K g L₀ ∧
      ∀ x ∈ J, ∀ y ∈ J, p x < p y → a.arg (p x) (p y) = e.select 0 π + L₀ x y := by
  obtain ⟨n, hn⟩ := OneTurn h hl hj hp ho hc hv
  refine ⟨fun z w => L z w + n * fullTurn, ShiftLift hl n, fun x hx y hy hxy => ?_⟩
  have := hn x hx y hy hxy
  linarith

end IGBlueprint.Lib.N27_1
