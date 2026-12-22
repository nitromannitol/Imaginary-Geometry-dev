import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import InteractingSLE.GFF.Markov

/-! 27.1: the constant receiver value of the representative. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem TransferReceiver {f : ℂ → ℂ} {g : ℂ → ℝ} {y c : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 y, Tendsto (fun z => g (f z) - c) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0)) :
    ∀ᶠ t : ℝ in 𝓝 y, Tendsto (fun z => g (f z)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 c) := by

  filter_upwards [h] with t ht
  have h1 := ht.add_const c
  rw [zero_add] at h1
  exact h1.congr fun z => by ring

end IGBlueprint.Lib.N27_1
