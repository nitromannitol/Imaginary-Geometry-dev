import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomConnect
import IGBlueprint.Lib.N8_1_ActivePiece
/-! 8.1/87: an active step appends a piece of weight zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem FireJoin {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor} {a : Stage}
    (ha : FireOK k s p.2.1 a) (hs : Source8 k s u p a) :
    ∃ B : Curve, (afterFire p a).2.2.2 = p.2.2.2.join B ∧ Piece8 s u p.2.2.2 B 0 := by
  obtain ⟨h, ⟨P, n, hPk, hPs, hPu, hgeom, hnd, hw, -, hpast, hchart⟩, -⟩ := hs
  have hgen : a.generated := ha.1
  have hcl := path_in_closure_half hgen
  obtain ⟨y, α, -, hcont, -⟩ := hgeom.chart_spec hnd
  refine ⟨N42_1RecordOperations.mapCurve p.1 (Curve.ofRaw (PathMeasurable.raw a)), ?_, ?_⟩
  · unfold afterFire
    split_ifs <;> rfl
  · rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen),
      N42_1RecordOperations.mapCurve_eq hcont hchart hcl, ← hpast]
    exact ActivePiece hgeom hnd (by rw [hw]; exact ha)

end IGBlueprint.Lib.N8_1StageAlign
