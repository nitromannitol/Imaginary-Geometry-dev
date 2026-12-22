import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_RealInverse

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem UniformCompose {F A : SphereMap} {G B : ℕ → SphereMap}
    (hf : ContinuousOn F (closure half)) (hu : Uniform8 F G) (ha : Uniform8 A B)
    (hx : MapsTo A (closure half) (closure half))
    (hy : ∀ n, MapsTo (B n) (closure half) (closure half)) :
    Uniform8 (F ∘ A) (fun n => G n ∘ B n) := by
  intro ε hε
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  filter_upwards [hu (ε / 2) (half_pos hε), ha δ hδ] with n h1 h2 z hz
  have hA := hδf _ (hy n hz) _ (hx hz) (h2 z hz)
  have hB := h1 _ (hy n hz)
  calc dist (G n (B n z)) (F (A z))
      ≤ dist (G n (B n z)) (F (B n z)) + dist (F (B n z)) (F (A z)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hB hA
    _ = ε := add_halves ε

end IGBlueprint.Lib.N8_1StageAlign
