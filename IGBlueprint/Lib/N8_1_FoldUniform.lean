import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_RealInverse
import IGBlueprint.Lib.N8_1_TravelSub
/-! 8.1/74: folded charts converge uniformly on the closed half plane. -/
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
theorem FoldUniform {p : Chart8} {q : ℕ → Chart8} (h : Tendsto q atTop (𝓝 p)) :
    Uniform8 (foldChart p) (fun n => foldChart (q n)) := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn z hz
  have e : ∀ F : Chart8, foldChart F z = F ⟨z, hz⟩ := by
    intro F
    show N42_1ChartRead.eval F (N6_3Inv.foldS z) = _
    rw [show N6_3Inv.foldS z = z from foldS_eqOn hz]
    unfold N42_1ChartRead.eval
    rw [dif_pos hz]
  rw [e, e]
  exact (ContinuousMap.dist_apply_le_dist _).trans_lt hn

end IGBlueprint.Lib.N8_1StageAlign
