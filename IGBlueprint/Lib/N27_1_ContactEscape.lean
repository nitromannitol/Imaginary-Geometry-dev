import IGBlueprint.Lib.N27_1_BaseEscape
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

/-- IG 27.1 card 400: an interval of outside contacts gives real escape. -/
theorem ContactEscape {A : Window} {f : ℂ → ℂ} {I : Set ℝ} (hi : IsOpen I)
    (hf : ∀ t ∈ I, ∃ p ∉ points A, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p))
    {t : ℝ} (ht : t ∈ I) :
    realEscape A f t := by
  filter_upwards [hi.mem_nhds ht] with s hs
  exact hf s hs

end IGBlueprint.Lib.N27_1
