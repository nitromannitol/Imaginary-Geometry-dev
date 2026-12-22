import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_ClearCum
import IGBlueprint.Lib.N8_1_MapSimple
import IGBlueprint.Lib.N8_1_LocalChange
import IGBlueprint.Lib.N8_1_WalkShape
import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomBase
/-! 8.1/90: the mapped walk is a piece of weight `w.cum s 0 + 2`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem WalkPiece {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : CursorGeom k s u h c) (hl : c.done = false) :
    Piece8 s u c.past ((walk8 s c.w).map c.chart) (c.w.cum s 0 + 2) := by
  obtain ⟨hWs, hW0, hWa, hWo⟩ := WalkShape s c.w
  obtain ⟨hBs, hfin, hint, hin⟩ := MapSimple hc hl hWs hW0 hWa
  refine ⟨hBs, hfin, hint, fun t ht => ?_⟩
  obtain ⟨y, α, -, hcont, -, -, -, -, -, -, -, -, hray, -, hmono, hcum, -⟩ := hc.chart_spec hl
  have hord : c.w.ordered := hc.word_ok.1
  have hpt : ∀ t' ∈ Ioo (0 : ℝ) 1, ∃ r, Clear8 s c.w r ∧
      ((walk8 s c.w).map c.chart).run t' = c.chart (realPt (s.sign * r)) := fun t' ht' => by
    obtain ⟨z, hz, e⟩ := hin t' ht'
    obtain ⟨r, hr, rfl⟩ := hWo z hz
    exact ⟨r, hr, e⟩
  have hsign : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hpos : ∀ r : ℝ, 0 < r → c.chart (realPt (s.sign * r)) ∈ s.physicalRay := fun r hr =>
    hray _ (by rw [← mul_assoc, hsign, one_mul]; exact hr)
  have hev : ∀ᶠ t' in 𝓝 t, ((walk8 s c.w).map c.chart).run t' ∈ s.physicalRay := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    obtain ⟨r, hr, e⟩ := hpt t' ht'
    rw [e]; exact hpos r hr.1
  obtain ⟨r, hr, e⟩ := hpt t ht
  obtain ⟨R, hR, hconst⟩ := ClearCum hord hr
  have hne : c.chart (realPt (s.sign * r)) ≠ pole := by
    obtain ⟨x, -, hx⟩ := hpos r hr.1
    rw [← hx]; exact OnePoint.coe_ne_infty (x : ℂ)
  have habs : |(value (c.chart (realPt (s.sign * r)))).re| =
      s.sign * (value (c.chart (realPt (s.sign * r)))).re := by
    obtain ⟨x, hx, hxe⟩ := hpos r hr.1
    have hx' : 0 < s.sign * x := hx
    have hv : (value (realPt x)).re = x := by simp [value, realPt, pt]
    rw [← hxe, hv]
    cases s <;> simp only [Side.sign] at hx' ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hval := wall_val_eq_along_ray (s := s) (u := u) (w := c.w) (f := c.chart)
    hcont hray hmono hcum (t₀ := r) (t₁ := R) (v := c.w.cum s 0 + 2) hr.1.le hR hne habs
    (fun t' ht' => by rw [hconst t' ht']; ring)
  unfold local8
  rw [if_pos hev, e]
  exact hval

end IGBlueprint.Lib.N8_1StageAlign
