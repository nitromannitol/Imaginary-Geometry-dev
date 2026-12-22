import IGBlueprint.Lib.N42_1RawRecords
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
import IGBlueprint.Lib.N8_1_BeginRealized
/-! 8.1/62: a walked step advances the realizing pass. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem AdvanceWalk {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) {h : HField} (h0 : Reached k s u p h)
    (hn : ¬p.2.1.ready) (he : (p.2.1.sites s ∩ s.ray).Nonempty) :
    let x := N7_3Geometry.connectX s p.2.1
    Reached k s u (afterWalk k s p) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h) := by
  intro x
  obtain ⟨P, n, hPk, hPs, hPu, hgeom, hnd, hw, hh, hpast, hchart⟩ := h0
  have hnr : ¬ (P.cursor n).w.ready := by rw [hw]; exact hn
  have hcon := cursorGeom_connect hk hgeom hnd hnr
  have hE : ¬ (P.cursor n).w.sites s ∩ s.ray = ∅ := by rw [hw]; exact he.ne_empty
  have hx : s.sign * sInf (abs '' ((P.cursor n).w.sites s ∩ s.ray)) = x := by rw [hw]; rfl
  have hstep : P.cursor (n+1) = (P.cursor n).connect k s := by
    rw [cursor_succ, hPk, hPs]
    simp [Cursor.step, hnd, hnr]
  have hc : (P.cursor n).connect k s =
      ⟨(P.cursor n).chart ∘ translate x, (P.cursor n).w.atNewRoot k x,
        pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) (P.cursor n).h,
        (P.cursor n).past.join ((linePiece 0 x).map (P.cursor n).chart), false⟩ := by
    unfold Cursor.connect
    simp only [if_neg hE, hx]
  have haw : afterWalk k s p =
      (N42_1RecordOperations.compCode (p.1,N42_1RecordOperations.translateCode x),
        N42_1RootCode.root k p.2.1 x, false,
        p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
          (Curve.ofRaw (N42_1RecordOperations.rawLine x)))) := by
    unfold afterWalk
    rw [if_neg he.ne_empty]
  have hord : p.2.1.ordered := hw ▸ hgeom.word_ok.1
  obtain ⟨y, α, -, hcont, -⟩ := hgeom.chart_spec hnd
  have htr : (linePiece 0 x).trace ⊆ closure half := by
    rw [N42_1RawRecords.line_trace]
    rintro _ ⟨t, -, rfl⟩
    exact N1_1.pt_mem_cl (by simp)
  refine ⟨P, n+1, hPk, hPs, hPu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep]; exact hcon
  · rw [hstep, hc]
  · rw [hstep, hc, haw]
    change (P.cursor n).w.atNewRoot k x = N42_1RootCode.root k p.2.1 x
    rw [hw, N42_1UpdateExact.root_eq hord]
  · rw [hstep, hc]
    change pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) (P.cursor n).h =
      pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h
    rw [hh]
  · rw [hstep, hc, haw]
    change (P.cursor n).past.join ((linePiece 0 x).map (P.cursor n).chart) =
      p.2.2.2.join (N42_1RecordOperations.mapCurve p.1
        (Curve.ofRaw (N42_1RecordOperations.rawLine x)))
    rw [hpast, N42_1RecordOperations.linePiece_eq,
      N42_1RecordOperations.mapCurve_eq hcont hchart htr]
  · intro z
    rw [hstep, hc, haw]
    change N42_1RecordOperations.compCode (p.1,N42_1RecordOperations.translateCode x) z =
      (P.cursor n).chart (translate x z)
    rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps x),
      hchart ⟨N42_1RecordOperations.translateCode x z,
        N42_1RecordOperations.translateCode_maps x z⟩]
    rfl

end IGBlueprint.Lib.N8_1StageAlign
