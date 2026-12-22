import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N25_6TerminalMatchBanks
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N27_1_LocalBank

/-! 27.1: the odd extension rule gives boundary limits near a real point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

theorem LocalOdd {f : ℂ → ℂ} {c : ℝ} {A : Window} (hd : DifferentiableOn ℂ f IGBlueprint.H)
    (hi : InjOn f IGBlueprint.H) (hm : MapsTo f IGBlueprint.H (points A))
    (he : realEscape A f c) {ψ g m : ℂ → ℝ} {v : ℝ}
    (h : ∀ᶠ w in 𝓝[IGBlueprint.H] (c : ℂ), ψ (f w) = v)
    (ho : ∀ {r : ℝ} {u : ℂ → ℂ}, BankChartHyp[points A,r,u] →
      (∀ z ∈ u '' halfDisk r, ψ z = v) → OddAcrossHyp[r,(g-m) ∘ u]) :
    ∀ᶠ t : ℝ in 𝓝 c, Tendsto (fun z => g (f z) - m (f z)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by

  obtain ⟨r, hr, hb, hψ⟩ := LocalBank hd hi hm he h
  have hodd := ho hb hψ
  filter_upwards [Ioo_mem_nhds (show c - r < c by linarith) (show c < c + r by linarith)] with t ht
  exact translated_odd_limit hodd ht

end IGBlueprint.Lib.N27_1
