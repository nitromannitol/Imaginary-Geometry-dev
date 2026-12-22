import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_WalkJoin
import IGBlueprint.Lib.N8_1_SameZero
import IGBlueprint.Lib.N8_1_AppendSync
/-! 8.1/93: synchronized cuts survive a walk step. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem WalkSync {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q) (hs : Sync8 s u v p.2.2.2 (fun n => (q n).2.2.2))
    (hk : ordinary k) (hr : Realized k s u p) (ht : ∀ n, Realized k s (v n) (q n)) :
    Sync8 s u v (afterWalk k s p).2.2.2 (fun n => (afterWalk k s (q n)).2.2.2) := by
  obtain ⟨B, hB, hP⟩ := WalkJoin hk h.good hr
  choose D hD hQ using fun n => WalkJoin hk (h.goods n) (ht n)
  have e : (fun n => (afterWalk k s (q n)).2.2.2) = fun n => (q n).2.2.2.join (D n) :=
    funext hD
  rw [hB, e]
  refine AppendSync hs h.pasts hP (fun n => ?_)
  rw [← SameZero h.moving s n]
  exact hQ n

end IGBlueprint.Lib.N8_1StageAlign
