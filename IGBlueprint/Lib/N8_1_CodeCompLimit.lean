import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N8_1_TravelSub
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

theorem CodeCompLimit {F G : Chart8} {f g : ℕ → Chart8}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hG : ∀ z, G z ∈ closure half) (hr : ∀ n z, g n z ∈ closure half) :
    Tendsto (fun n => compCode (f n,g n)) atTop (𝓝 (compCode (F,G))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hf (ε/3) (by positivity),
    Metric.tendsto_nhds.1 hg δ hδ] with n hfn hgn
  have h : dist (compCode (f n,g n)) (compCode (F,G)) ≤ 2*ε/3 := by
    apply (ContinuousMap.dist_le (by positivity)).2
    intro z
    rw [compCode_eq (hr n), compCode_eq hG]
    have h1 : dist (f n ⟨g n z,hr n z⟩) (F ⟨g n z,hr n z⟩) ≤ ε/3 :=
      (ContinuousMap.dist_apply_le_dist _).trans hfn.le
    have h2 : dist (F ⟨g n z,hr n z⟩) (F ⟨G z,hG z⟩) ≤ ε/3 := by
      refine (hu ?_).le
      rw [Subtype.dist_eq]
      exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist z) hgn
    calc dist (f n ⟨g n z,hr n z⟩) (F ⟨G z,hG z⟩)
        ≤ dist (f n ⟨g n z,hr n z⟩) (F ⟨g n z,hr n z⟩)
          + dist (F ⟨g n z,hr n z⟩) (F ⟨G z,hG z⟩) := dist_triangle _ _ _
      _ ≤ 2*ε/3 := by linarith
  exact lt_of_le_of_lt h (by linarith)

end IGBlueprint.Lib.N8_1StageAlign
