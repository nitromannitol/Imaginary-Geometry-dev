import IGBlueprint.Lib.N27_1CorridorPlace
import IGBlueprint.Lib.N25_6TerminalMatched
import IGBlueprint.Lib.N2_2Ref
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 210: the bound at the launch tip survives subtracting the word mean. -/
theorem StartBound {m : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} {k : ℝ} (w : Word)
    (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |m (f z) - chi k * a z| ≤ M) :
    ∃ δ > 0, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) δ ∩ IGBlueprint.H,
      |m (f z) - chi k * a z - w.mean k z| ≤ M := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨B, hB⟩ := (N2_2Integrand.mean_ext w k).2.1
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hM)
  exact ⟨δ, hδ, M+B, fun z hz => (abs_sub _ _).trans (add_le_add (h hz.1 hz.2) (hB z hz.2))⟩

end IGBlueprint.Lib.N27_1
