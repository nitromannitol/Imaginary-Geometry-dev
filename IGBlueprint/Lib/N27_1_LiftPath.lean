import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn

/-! 27.1: the bank lift is a continuous argument along a path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def bankLift (f : Flattening) (g : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (x : ℝ) (w : ℂ) :=
  L w x + f.L (g w) (g x)

theorem LiftPath {K : Set ℂ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {f : Flattening}
    (hc : ContinuousOn g K) (hi : InjOn g K) (hl : PairLift K g L)
    (hf : PairLift univ f.F f.L) {x : ℝ} (hx : (x : ℂ) ∈ K) (hz : f.F (g x) = 0)
    {w : unitInterval → ℂ} (hw : Continuous w)
    (hK : ∀ t, w t ∈ K) (hn : ∀ t, w t ≠ (x : ℂ)) :
    Continuous (fun t => bankLift f g L x (w t)) ∧
      ∀ t, ArgOf (bankLift f g L x (w t)) ((-f.F (g (w t))) / ((x : ℂ) - w t)) := by

  constructor
  · unfold bankLift
    refine Continuous.add ?_ ?_
    · have h1 : Continuous fun t => (w t, (x : ℂ)) := hw.prodMk continuous_const
      exact hl.1.comp_continuous h1 fun t => ⟨hK t, hx, hn t⟩
    · have hgw : Continuous fun t => g (w t) := hc.comp_continuous hw hK
      have h1 : Continuous fun t => (g (w t), g (x : ℂ)) := hgw.prodMk continuous_const
      exact hf.1.comp_continuous h1 fun t =>
        ⟨mem_univ _, mem_univ _, hi.ne (hK t) hx (hn t)⟩
  · intro t
    have h := N27_2.pair_comp hl hi hf hx (hK t) (hn t).symm
    rw [hz, zero_sub] at h
    exact h

end IGBlueprint.Lib.N27_1
