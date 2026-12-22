import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomConnect
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N8_1_FireLaw
import IGBlueprint.Lib.N8_1_ZCodeTip
import IGBlueprint.Lib.N8_1_BeginRealized
/-! 8.1/60: a finite fired step advances the realizing pass. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem AdvanceFire {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) {a : Stage} {h : HField} (h0 : Reached k s u p h) (hr : p.2.1.ready)
    (he : sampleStage (k,p.2.1,h) = a) (ha : FireOK k s p.2.1 a) (ht : a.life ≠ ⊤) :
    Reached k s u (afterFire p a) (N62_4.activeCode k a h a.life.toNNReal) := by
  obtain ⟨P, n, hPk, hPs, hPu, hgeom, hnd, hw, hh, hpast, hchart⟩ := h0
  have hZ := ZCodeTip ha ht
  obtain ⟨hgen, hWc, hW0, hsimple, hdisj, htop, ht', -, hfroz⟩ := ha
  have hsample : sampleStage (k,(P.cursor n).w,(P.cursor n).h) = a := by rw [hw, hh]; exact he
  have hact := cursorGeom_activeStep hk hgeom hnd (hw ▸ hr) (by
    dsimp only
    rw [hsample, hw]
    exact ⟨hgen, hWc, hW0, hsimple, hdisj, htop, ht'⟩)
  have hstep : P.cursor (n+1) = (P.cursor n).activeStep k := by
    rw [cursor_succ, hPk, hPs]
    have hr' : (P.cursor n).w.ready := hw ▸ hr
    simp [Cursor.step, hnd, hr']
  have hs : (P.cursor n).activeStep k =
      ⟨(P.cursor n).chart ∘ a.zipChart a.life.toNNReal,
        a.reword (P.cursor n).w a.life.toNNReal, a.active k (P.cursor n).h a.life.toNNReal,
        (P.cursor n).past.join (a.path.map (P.cursor n).chart), false⟩ := by
    unfold Cursor.activeStep
    simp only [hsample, if_neg ht]
  have hfire : afterFire p a =
      (N42_1RecordOperations.compCode (p.1,N42_1StageChartCode.chartCode a a.life.toNNReal),
        N42_1WordReads.rewordC a p.2.1 a.life.toNNReal, false,
        p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (Curve.ofRaw (PathMeasurable.raw a)))) := by
    unfold afterFire
    simp only [if_neg ht]
  obtain ⟨y, α, -, hcont, -⟩ := hgeom.chart_spec hnd
  refine ⟨P, n+1, hPk, hPs, hPu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]; exact hact.1
  · rw [hstep, hs]
  · rw [hstep, hs, hfire]
    change a.reword (P.cursor n).w a.life.toNNReal = N42_1WordReads.rewordC a p.2.1 a.life.toNNReal
    rw [hw, N42_1WordReads.rewordC_eq hfroz]
  · rw [hstep, hs]
    change a.active k (P.cursor n).h a.life.toNNReal = N62_4.activeCode k a h a.life.toNNReal
    rw [hh, N62_4.activeCode_eq hWc hW0]
  · rw [hstep, hs, hfire]
    change (P.cursor n).past.join (a.path.map (P.cursor n).chart) =
      p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (Curve.ofRaw (PathMeasurable.raw a)))
    rw [hpast, ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen),
      N42_1RecordOperations.mapCurve_eq hcont hchart (N7_3Geometry.path_in_closure_half hgen)]
  · intro z
    rw [hstep, hs, hfire]
    change N42_1RecordOperations.compCode (p.1,zCode a) z =
      (P.cursor n).chart (a.zipChart a.life.toNNReal z)
    rw [N42_1RecordOperations.compCode_eq hZ.2.1, hchart ⟨zCode a z, hZ.2.1 z⟩]
    exact congrArg (P.cursor n).chart (hZ.1 z)

end IGBlueprint.Lib.N8_1StageAlign
