import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N7_3GeomTermPiece
import IGBlueprint.Lib.N7_3GeomTermConnect
import IGBlueprint.Lib.N8_1_ExtendAffine
import IGBlueprint.Lib.N8_1_WalkRealized
/-! 8.1/66: a terminal ray step is affinely normalized. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem RayAffine {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) (hu : u.valid) (hw : PassWordOK k s p.2.1) (h : Realized k s u p)
    (hn : ¬p.2.1.ready) (he : p.2.1.sites s ∩ s.ray = ∅) :
    let C := (afterWalk k s p).2.2.2
    ArcGood8 s u C ∧ Affine8 s C (foldChart p.1) := by
  intro C
  haveI : IsProbabilityMeasure (p.2.1.field k) := isProbabilityMeasure_word_field hk.1 p.2.1
  obtain ⟨h0, P, n, hPk, hPs, hPu, hgeom, hnd, hw, -, hpast, hchart⟩ := h.2.exists
  have hnr : ¬ (P.cursor n).w.ready := by rw [hw]; exact hn
  have hE : (P.cursor n).w.sites s ∩ s.ray = ∅ := by rw [hw]; exact he
  have e : P.cursor (n+1) = (P.cursor n).connect k s := by
    rw [cursor_succ, hPk, hPs]
    simp [Cursor.step, hnd, hnr]
  have ec : (P.cursor n).connect k s = (P.cursor n).complete (alongRay s) := by
    unfold Cursor.connect
    simp only [if_pos hE]
  have hdone : (P.cursor (n+1)).done = true := by rw [e, ec]; rfl
  have hlen : P.length = n+1 := N7_3OnePass.length_eq_of_step hnd hdone
  have hg0 : CursorGeom k P.side P.data P.field (P.cursor n) := by rw [hPs, hPu]; exact hgeom
  have hg1 : CursorGeom k P.side P.data P.field (P.cursor (n+1)) := by
    rw [hPs, hPu, e]; exact cursorGeom_connect hk hgeom hnd hnr
  have hvalid : P.data.valid := by rw [hPu]; exact hu
  have hgood : P.good :=
    (pass_good_of_cursorGeom hk hPk hvalid ⟨n+1, hdone⟩ (by rw [hlen]; exact hg1)).1
  have htr : (alongRay s).trace ⊆ closure half := N7_3Base.alongRay_trace_subset s
  obtain ⟨y, α, -, hcont, -⟩ := hgeom.chart_spec hnd
  have haw : C = p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (alongRay s)) := by
    show (afterWalk k s p).2.2.2 = _
    unfold afterWalk
    rw [if_pos he]
  have harc : P.arc = C := by
    show (P.cursor P.length).past = C
    rw [hlen, e, ec, haw, N42_1RecordOperations.mapCurve_eq hcont hchart htr, ← hpast]
    rfl
  have hfree : Free8 s C := by
    rw [← harc, ← hPs]
    exact ⟨hgood.2.2.1, hgood.2.1, hgood.2.2.2.1⟩
  refine ⟨⟨P, hPs, hPu, hgood, harc⟩, ?_⟩
  obtain ⟨lam, y0, hlam, hloc, -, -⟩ :=
    terminal_connect_affine hk hPk hvalid n hlen hg0 hg1 hnd hnr
  have hfold : ∀ x ∈ closure half, foldChart p.1 x = (P.cursor n).chart x := by
    intro x hx
    show N42_1ChartRead.eval p.1 (N6_3Inv.foldS x) = _
    rw [show N6_3Inv.foldS x = x from foldS_eqOn hx]
    unfold N42_1ChartRead.eval
    rw [dif_pos hx]
    exact hchart ⟨x, hx⟩
  have hinc : inc8 s C = P.retained.chart := by
    rw [← harc, ← hPs]; rfl
  refine ExtendAffine (y := y0) hfree (continuous_foldChart p.1).continuousOn ?_ hlam ?_
  · intro z hz
    rw [hfold _ (N1_1.pt_mem_cl (le_of_lt hz))]
    exact hgeom.finite_on_cl hnd z (le_of_lt hz)
  · intro z hz
    have him : 0 ≤ ((lam : ℂ) * z + (y0 : ℂ)).im := by
      simpa using (mul_pos hlam hz).le
    rw [hinc, hloc z hz]
    show value ((P.cursor n).chart (pt _)) = value (foldChart p.1 (pt _))
    rw [hfold _ (N1_1.pt_mem_cl him)]

end IGBlueprint.Lib.N8_1StageAlign
