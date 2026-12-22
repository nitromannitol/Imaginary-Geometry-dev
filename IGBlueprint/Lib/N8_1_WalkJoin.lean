import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_WalkPiece
import IGBlueprint.Lib.N8_1_WalkRealized
/-! 8.1/91: a walk step appends a piece. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem WalkJoin {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) (hw : PassWordOK k s p.2.1) (h : Realized k s u p) :
    ∃ B : Curve, (afterWalk k s p).2.2.2 = p.2.2.2.join B ∧
      Piece8 s u p.2.2.2 B (p.2.1.cum s 0 + 2) := by
  haveI : IsProbabilityMeasure (p.2.1.field k) := isProbabilityMeasure_word_field hk.1 p.2.1
  obtain ⟨h0, P, n, hPk, hPs, hPu, hgeom, hnd, hw', -, hpast, hchart⟩ := h.2.exists
  obtain ⟨y, α, -, hcont, -⟩ := hgeom.chart_spec hnd
  have hcl : (walk8 s p.2.1).trace ⊆ closure half := fun z hz =>
    ((WalkShape s p.2.1).2.2.1 hz).1
  refine ⟨N42_1RecordOperations.mapCurve p.1 (walk8 s p.2.1), ?_, ?_⟩
  · unfold afterWalk walk8
    split_ifs <;> rfl
  · rw [N42_1RecordOperations.mapCurve_eq hcont hchart hcl, ← hpast, ← hw']
    exact WalkPiece hgeom hnd

end IGBlueprint.Lib.N8_1StageAlign
