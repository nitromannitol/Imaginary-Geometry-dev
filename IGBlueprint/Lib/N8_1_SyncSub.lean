import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_LocalChange

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem SyncSub {s : Side} {u : Wall} {v : ℕ → Wall} {C : Curve} {D : ℕ → Curve}
    (h : Sync8 s u v C D) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Sync8 s u (fun n => v (m n)) C (fun n => D (m n)) := by
  rcases h with ⟨hC, hD⟩ | ⟨k, L, Z, W, hZ, hW, hlim⟩
  · exact Or.inl ⟨hC, fun n => hD (m n)⟩
  · exact Or.inr ⟨k, L, Z, W ∘ m, hZ, fun n => hW (m n), fun j => (hlim j).comp hm⟩

end IGBlueprint.Lib.N8_1StageAlign
