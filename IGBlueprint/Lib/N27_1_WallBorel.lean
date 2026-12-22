import IGBlueprint.Lib.N27_1_DecisionMeas
import IGBlueprint.Lib.N27_1_DecideWall
import IGBlueprint.Lib.N27_1_ClockReader
import IGBlueprint.Lib.N27_1_AngleReader
import IGBlueprint.Lib.N27_1Half01

/-! Node 27.1, item I5: the wall event is Borel up to a null set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

theorem wallBorel {k : ℝ} (hk : flowing k) : I5 k := by
  intro e d _
  obtain ⟨R,hr⟩ := WallReadout.clockReader WallU
  obtain ⟨A,ha⟩ := WallReadout.angleReader hr
  refine ⟨_, WallReadout.decisionMeas hr ha e d, ?_⟩
  filter_upwards [Half.typical_ae hk e d] with x ht
  exact WallReadout.decideWall hk ht hr ha

end Items
end IGBlueprint.Lib.N27_1.Q025
