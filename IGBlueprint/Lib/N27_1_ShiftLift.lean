import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ShiftLift {K : Set ℂ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (hl : PairLift K g L) (n : ℤ) :
    PairLift K g (fun z w => L z w + n * fullTurn) := by
  refine ⟨hl.1.add continuousOn_const, fun z hz w hw hne => ?_⟩
  obtain ⟨⟨h0, h1⟩, hs⟩ := hl.2 z hz w hw hne
  refine ⟨⟨h0, ?_⟩, by simp only [hs]⟩
  have hc : cis (L z w + n * fullTurn) = cis (L z w) := by
    unfold cis fullTurn
    push_cast
    rw [add_mul, Complex.exp_add]
    have : Complex.exp ((n:ℂ) * (2 * (Real.pi:ℂ)) * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by ring⟩
    rw [this, mul_one]
  rw [hc]
  exact h1

end IGBlueprint.Lib.N27_1
