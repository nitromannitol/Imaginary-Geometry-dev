import IGBlueprint.Lib.N10_7Segments

/-!
# Connector steps stay on the physical ray

A running step that does not sample a stage appends a curve along the ray of the side of
the pass, so the added segment lies in the closure of the physical ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

theorem realPt_mem_closure_ray (s : Side) {t : ℝ} (ht : 0 ≤ s.sign * t) :
    realPt t ∈ closure s.physicalRay := by
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have htc : t ∈ closure s.ray := by
    cases s
    · have hr : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
      rw [hr, closure_Iio]; simpa [Side.sign] using ht
    · have hr : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
      rw [hr, closure_Ioi]; simpa [Side.sign] using ht
  exact map_mem_closure hc htc fun x hx => mem_image_of_mem _ hx

theorem alongRay_trace_sub_closure_ray (s : Side) :
    (alongRay s).trace ⊆ closure s.physicalRay := by
  rw [alongRay_eq_ofRaw, N4_1.trace_ofRaw]
  have hD : Dense (Ioo (0 : unitInterval) 1) := by
    rw [dense_iff_closure_eq, closure_Ioo (zero_ne_one)]
    ext u; exact ⟨fun _ => mem_univ _, fun _ => ⟨u.2.1, u.2.2⟩⟩
  refine ((rawAlongRay s).continuous.range_subset_closure_image_dense hD).trans
    (closure_mono ?_)
  rintro _ ⟨u, hu, rfl⟩
  have h0 : (0 : ℝ) < u := hu.1
  have h1 : (u : ℝ) < 1 := hu.2
  show (if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) ∈
    s.physicalRay
  rw [if_pos h1, mul_div_assoc]
  refine mem_image_of_mem _ (show 0 < s.sign * (s.sign * ((u : ℝ) / (1 - (u : ℝ)))) from ?_)
  have hq : 0 < (u : ℝ) / (1 - (u : ℝ)) := div_pos h0 (by linarith)
  cases s <;> simpa [Side.sign] using hq

theorem linePiece_zero_trace_sub_closure_ray (s : Side) {x : ℝ} (hx : 0 ≤ s.sign * x) :
    (linePiece 0 x).trace ⊆ closure s.physicalRay := by
  rw [N7_4.linePiece_trace]
  rintro _ ⟨t, ht, rfl⟩
  refine realPt_mem_closure_ray s ?_
  have : s.sign * (0 + t * (x - 0)) = t * (s.sign * x) := by ring
  rw [this]
  exact mul_nonneg ht.1 hx

/-- The segment added by a running step which samples no stage lies on the physical ray. -/
theorem connector_segment_trace (p : Pass) {n : ℕ}
    (hg : CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hg1 : CursorGeom p.k p.side p.data p.field (p.cursor (n + 1)))
    (hnd : (p.cursor n).done = false) (hnr : ¬ (p.cursor n).w.ready) :
    (segment p n).trace ⊆ closure p.side.physicalRay := by
  obtain ⟨_, _, _, hcont, _, _, _, _, _, _, _, _, hray, _⟩ := hg.chart_spec hnd
  have hstep : p.cursor (n + 1) = (p.cursor n).step p.k p.side := by
    unfold Pass.cursor
    rw [Function.iterate_succ_apply']
  have hfin : (p.cursor n).past.finish = (p.cursor n).chart (pt 0) := by
    have h := hg.finish_eq
    rwa [if_neg (by rw [hnd]; decide)] at h
  have hsub : closure p.side.physicalRay ⊆ closure half := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, -, rfl⟩
    exact N7_4.linePiece_trace_sub_closure_half x x (by
      rw [N7_4.linePiece_trace]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
  have himage : (p.cursor n).chart '' closure p.side.physicalRay ⊆
      closure p.side.physicalRay := by
    refine (hcont.mono hsub).image_closure.trans (closure_mono ?_)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hray x hx
  have key : ∀ X : Curve, X.trace ⊆ closure p.side.physicalRay → X.start = pt 0 →
      (p.cursor (n + 1)).past = (p.cursor n).past.join (X.map (p.cursor n).chart) →
      (segment p n).trace ⊆ closure p.side.physicalRay := by
    intro X hX h0 hpast
    have hXc : X.trace ⊆ closure half := hX.trans hsub
    have hm : (p.cursor n).past.finish = (X.map (p.cursor n).chart).start := by
      rw [hfin, curve_start_map isClosed_closure.isCompact hcont hXc, h0]
    have hseg : segment p n = X.map (p.cursor n).chart := by
      unfold segment
      rw [hpast]
      exact after_join_simple hm hg.piece.simple (hpast ▸ hg1.piece.simple)
    rw [hseg, curve_trace_map isClosed_closure.isCompact hcont hXc]
    exact (image_mono hX).trans himage
  have hE : (p.cursor (n + 1)).past = ((p.cursor n).connect p.k p.side).past := by
    rw [hstep]
    unfold Cursor.step
    rw [if_neg (by rw [hnd]; decide), if_neg hnr]
  unfold Cursor.connect Cursor.complete at hE
  dsimp only at hE
  split at hE
  · exact key (alongRay p.side) (alongRay_trace_sub_closure_ray _) (alongRay_start _) hE
  · next hne =>
    refine key _ (linePiece_zero_trace_sub_closure_ray _ ?_)
      (by rw [N7_4.linePiece_start]; simp [realPt, pt]) hE
    have h2 : p.side.sign * p.side.sign = 1 := by cases p.side <;> norm_num [Side.sign]
    rw [← mul_assoc, h2, one_mul]
    exact Real.sInf_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg y)

end IGBlueprint.Lib.N10_7
