import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import InteractingSLE.GFF.Markov

/-! 27.1: the flank values pass to the grounded representative. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem TransferFlanks {f : ℂ → ℂ} {g m a : ℂ → ℝ} {k : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun z => g (f z) - m (f z)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0))
    (hl : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → Tendsto (fun z => m (f z) - chi k * a z)
      (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k))) :
    ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → Tendsto (fun z => g (f z) - chi k * a z)
      (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k)) := by

  filter_upwards [h, hl] with t h1 h2 ht
  have h3 := h1.add (h2 ht)
  rw [zero_add] at h3
  exact h3.congr fun z => by ring

end IGBlueprint.Lib.N27_1
