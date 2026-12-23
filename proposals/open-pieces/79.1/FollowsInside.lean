import IGBlueprint.S79GaussianData

/-! # 79.1: the interior clause of line 1 inside a given open set

`FollowsInside` is the clause of `AnnularCut.follows` in the open strip, for line 1 of a cut stopped before it lands, with the
largest disc inside an open set which is given before the field. It is used for the second line (`SecondRemainder`). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.FollowsInside79

open IGBlueprint AnnularCut MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-- At every time `0 < t < 1` at which line `true` of a cut is in `Ω`, it runs, around the time `t`, along a disc ray from a rational
point whose discs lie in `Ω`. -/
def FollowsInside (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ I.openStrip →
    ∀ᵐ h ∂I.gaussian p, ∀ G : Curve, I.lineBefore p h true G → ∀ t ∈ Ioo (0 : ℝ) 1,
      G.run t ∈ I.strip → value (G.run t) ∈ Ω →
        ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
          z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip ∧ Metric.ball c ε ⊆ Ω ∧
          0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
          (G.part a b).subarc (I.localRay p true (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h)

theorem followsInside (p : PairParameters) (hp : p.good) : FollowsInside p := by
  sorry

end IGBlueprint.FollowsInside79
