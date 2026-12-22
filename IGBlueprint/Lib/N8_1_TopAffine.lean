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
import IGBlueprint.Lib.N8_1_AdvanceFire
import IGBlueprint.Lib.N8_1_FireSource
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1LiftChart
import IGBlueprint.Lib.N1_1Curve
/-! 8.1/67: a terminal active step is affinely normalized. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem TopAffine {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) (hu : u.valid) {a : Stage} (h : Source8 k s u p a)
    (hr : p.2.1.ready) (ha : FireOK k s p.2.1 a) (ht : a.life = ⊤) :
    let C := (afterFire p a).2.2.2
    Free8 s a.path ∧ ArcGood8 s u C ∧ Affine8 s C (foldChart p.1 ∘ inc8 s a.path) := by
  intro C
  obtain ⟨h0, ⟨P, n, hPk, hPs, hPu, hgeom, hnd, hw, hh, hpast, hchart⟩, hsamp⟩ := h
  obtain ⟨hgen, hWc, hW0, hsimple, hdisj, htop, ht', -, -⟩ := ha
  have hfin := htop ht
  have hcl := path_in_closure_half hgen
  have hstart : a.path.start = pt 0 := by
    rw [N4_3Start.path_start hgen]; simp [realPt]
  have hfa : Free8 s a.path := ⟨hsimple, ⟨hstart, hfin, hcl⟩, hdisj⟩
  have hsample : sampleStage (k,(P.cursor n).w,(P.cursor n).h) = a := by rw [hw, hh]; exact hsamp
  have hrd : (P.cursor n).w.ready := by rw [hw]; exact hr
  have e : P.cursor (n+1) = (P.cursor n).activeStep k := by
    rw [cursor_succ, hPk, hPs]
    simp [Cursor.step, hnd, hrd]
  have ec : (P.cursor n).activeStep k = (P.cursor n).complete a.path := by
    unfold Cursor.activeStep
    simp only [hsample, if_pos ht]
  have hdone : (P.cursor (n+1)).done = true := by rw [e, ec]; rfl
  have hlen : P.length = n+1 := N7_3OnePass.length_eq_of_step hnd hdone
  have hact := cursorGeom_activeStep hk hgeom hnd hrd (by
    dsimp only
    rw [hsample, hw]
    exact ⟨hgen, hWc, hW0, hsimple, hdisj, htop, ht'⟩)
  have hg0 : CursorGeom k P.side P.data P.field (P.cursor n) := by rw [hPs, hPu]; exact hgeom
  have hg1 : CursorGeom k P.side P.data P.field (P.cursor (n+1)) := by
    rw [hPs, hPu, e]; exact hact.1
  have hvalid : P.data.valid := by rw [hPu]; exact hu
  have hgood : P.good :=
    (pass_good_of_cursorGeom hk hPk hvalid ⟨n+1, hdone⟩ (by rw [hlen]; exact hg1)).1
  obtain ⟨y, α, -, hcont, -⟩ := hgeom.chart_spec hnd
  have haf : C = p.2.2.2.join
      (N42_1RecordOperations.mapCurve p.1 (Curve.ofRaw (PathMeasurable.raw a))) := by
    show (afterFire p a).2.2.2 = _
    unfold afterFire
    simp only [if_pos ht]
  have harc : P.arc = C := by
    show (P.cursor P.length).past = C
    rw [hlen, e, ec, haf, ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen),
      N42_1RecordOperations.mapCurve_eq hcont hchart hcl, ← hpast]
    rfl
  have hfree : Free8 s C := by
    rw [← harc, ← hPs]
    exact ⟨hgood.2.2.1, hgood.2.1, hgood.2.2.2.1⟩
  refine ⟨hfa, ⟨P, hPs, hPu, hgood, harc⟩, ?_⟩
  have haN : let aN := sampleStage (k,(P.cursor n).w,(P.cursor n).h)
      aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧ aN.path.Simple ∧ halfChord aN.path ∧
        Disjoint aN.path.trace P.side.opp.physicalRay := by
    dsimp only
    rw [hsample, hPs]
    exact ⟨hgen, hWc, hW0, hsimple, hfa.2.1, hdisj⟩
  obtain ⟨lam, y0, hlam, hloc, -, -⟩ :=
    terminal_active_affine hk hPk hvalid n hlen hg0 hg1 hnd hrd haN
  have hfold : ∀ x ∈ closure half, foldChart p.1 x = (P.cursor n).chart x := by
    intro x hx
    show N42_1ChartRead.eval p.1 (N6_3Inv.foldS x) = _
    rw [show N6_3Inv.foldS x = x from foldS_eqOn hx]
    unfold N42_1ChartRead.eval
    rw [dif_pos hx]
    exact hchart ⟨x, hx⟩
  have hF := FullChart hfa
  have hinc : inc8 s C = P.retained.chart := by
    rw [← harc, ← hPs]; rfl
  have hfinite : ∀ w : ℂ, 0 < w.im → inc8 s a.path (pt w) ≠ pole := fun w hw' h => by
    have := hF.2.1 (N1_1.pt_mem_cl (le_of_lt hw')) N1_1.pole_mem_closure_half
      (h.trans hF.2.2.2.2.1.symm)
    exact OnePoint.coe_ne_infty w this
  refine ExtendAffine (y := y0) hfree
    ((continuous_foldChart p.1).comp_continuousOn hF.1) ?_ hlam ?_
  · intro z hz
    have hq : inc8 s a.path (pt z) ∈ closure half := hF.2.2.1 (N1_1.pt_mem_cl (le_of_lt hz))
    rw [Function.comp_apply, hfold _ hq]
    have hv := N17_2Chart.pt_value (hfinite z hz)
    have hv0 : 0 ≤ (value (inc8 s a.path (pt z))).im := N1_1.mem_closure_half (hv.symm ▸ hq)
    rw [← hv]
    exact hgeom.finite_on_cl hnd _ hv0
  · intro z hz
    have him : 0 < ((lam : ℂ) * z + (y0 : ℂ)).im := by simpa using mul_pos hlam hz
    have hl := hloc z hz
    rw [hsample, hPs] at hl
    have hq : inc8 s a.path (pt ((lam : ℂ) * z + (y0 : ℂ))) ∈ closure half :=
      hF.2.2.1 (N1_1.pt_mem_cl him.le)
    rw [hinc, hl]
    show value ((P.cursor n).chart (inc8 s a.path (pt _))) =
      value (foldChart p.1 (inc8 s a.path (pt _)))
    rw [hfold _ hq]

end IGBlueprint.Lib.N8_1StageAlign
