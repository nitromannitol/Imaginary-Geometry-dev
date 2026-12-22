import IGBlueprint.Lib.N27_1_OnRecord
import IGBlueprint.Lib.N27_1_ReturnSum

/-! Node 27.1, item I15: the trial probabilities diverge in the original experiment. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

theorem divergence {k : ℝ} (hk : flowing k) : I15 k := by
  intro Ω mΩ d hv j p hp S hS _ hs h
  apply Diverge.returnSum hv hp
  filter_upwards [h] with r hr
  intro he
  obtain ⟨c,hc,hb⟩ := hr he
  exact Diverge.onRecord hk hv hp hc hS hs hb

end Items
end IGBlueprint.Lib.N27_1.Q025
