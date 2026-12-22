import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_RealInverse
import IGBlueprint.Lib.N8_1_DownChart
/-! 8.1/112: uniform convergence of incident charts gives convergence of the codes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact
theorem DownCodesLimit {s : Side} {C : Curve} {D : ℕ → Curve}
    (hc : Free8 s C) (hd : ∀ n, Free8 s (D n))
    (hu : Uniform8 (inc8 s C) (fun n => inc8 s (D n))) :
    Tendsto (fun n => downCode8 s (D n)) atTop (𝓝 (downCode8 s C)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu (ε/2) (half_pos hε)] with n hn
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun z => ?_) (half_lt_self hε)
  rw [(DownChart s).2 _ (hd n) z, (DownChart s).2 _ hc z]
  exact (hn _ (N7_3Pocket.exchange_mem_closure_half z.2)).le

end IGBlueprint.Lib.N8_1StageAlign
