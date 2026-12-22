import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N17_2Far

/-! 27.1: the open room where a map stays near `-i`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.Foundations.ThetaCurve

def room (f : ℂ → ℂ) := interior {z | z ∈ IGBlueprint.H → ‖f z + Complex.I‖ < 2}

theorem WindowRoom {f : ℂ → ℂ} (hc : ContinuousOn f IGBlueprint.H)
    {p : ℂ} (h0 : Tendsto f (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 p))
    (hp : ‖p + Complex.I‖ < 2) {y : ℝ}
    (hy : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-Complex.I))) :
    (0 : ℂ) ∈ room f ∧ (y : ℂ) ∈ room f ∧
      ∀ z ∈ IGBlueprint.H, ‖f z + Complex.I‖ < 2 → z ∈ room f := by
  have key : ∀ (z q : ℂ), Tendsto f (𝓝[IGBlueprint.H] z) (𝓝 q) → ‖q + Complex.I‖ < 2 →
      z ∈ room f := by
    intro z q h hq
    refine mem_interior_iff_mem_nhds.2 ?_
    exact eventually_nhdsWithin_iff.1 (((h.add_const Complex.I).norm).eventually_lt_const hq)
  exact ⟨key 0 p h0 hp, key y (-Complex.I) hy (by simp),
    fun z hz hn => key z (f z) (hc z hz) hn⟩

end IGBlueprint.Lib.N27_1
