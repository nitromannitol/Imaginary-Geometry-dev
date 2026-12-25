import MoT.S04B3CA
import MoT.S04B3CD

/-!
# 4.B3c, part E: block and reversed block are read from the marks and from the reflected marks
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B6b
open scoped NNReal ENNReal Classical

namespace MoT.S04B3C

variable {x : ℝ≥0 → ℝ} {l : ℝ≥0 → ℝ≥0}

/-- The points `g v` for the labels `v` of gaps in `(u,u')`. -/
def pts (l : ℝ≥0 → ℝ≥0) (u u' : ℝ≥0) (g : ℝ≥0 → Pt) : Measure Pt :=
  Measure.sum fun v : gapLabels l => if u < (v : ℝ≥0) ∧ (v : ℝ≥0) < u' then Measure.dirac (g v) else 0

theorem lintegral_pts (u u' : ℝ≥0) (g : ℝ≥0 → Pt) (f : Pt → ℝ≥0∞) :
    ∫⁻ p, f p ∂pts l u u' g = ∑' v : gapLabels l, if u < (v : ℝ≥0) ∧ (v : ℝ≥0) < u' then f (g v) else 0 := by
  rw [pts, lintegral_sum_measure]
  refine tsum_congr fun v => ?_
  split_ifs
  · exact lintegral_dirac _ _
  · exact lintegral_zero_measure _

theorem toC_apply' {f : ℝ≥0 → ℝ} (h : Continuous f) (t : ℝ≥0) : toC f t = f t := by rw [toC, dite_eq_left h]; rfl

theorem gapMark_mem_good (h : GoodPath x l) {v : ℝ≥0} (hv : v ∈ gapLabels l) : gapMark l x v ∈ good := by
  obtain ⟨s, hs⟩ := exists_piece_pos h hv
  refine ⟨invR l v - invL l v - s, ?_⟩
  show 0 < toC (piece x (invL l v) (invR l v)) (invR l v - invL l v - (invR l v - invL l v - s))
  rw [toC_apply' (continuous_piece h.cont _ _)]
  rcases le_total s (invR l v - invL l v) with h1 | h1
  · rwa [tsub_tsub_cancel_of_le h1]
  · rw [tsub_eq_zero_of_le h1, tsub_zero]
    rw [piece, min_eq_right h1] at hs
    rwa [piece, min_self]

theorem restrict_marks (h : GoodPath x l) (u u' : ℝ≥0) :
    (markMeasure (gapLabels l) (gapMark l x)).restrict (Ioo u u' ×ˢ good) = pts l u u' fun v => (v, gapMark l x v) := by
  have hB : MeasurableSet (Ioo u u' ×ˢ good) := measurableSet_Ioo.prod measurableSet_good
  rw [markMeasure, Measure.restrict_sum _ hB, pts]
  congr 1
  funext v
  rw [restrict_dirac' hB]
  exact if_congr ⟨fun hm => hm.1, fun hm => ⟨hm, gapMark_mem_good h v.2⟩⟩ rfl rfl

theorem map_marks (u u' : ℝ≥0) (g : ℝ≥0 → Pt) : (pts l u u' g).map (refl u u') = pts l u u' fun v => refl u u' (g v) := by
  have hm := measurable_refl u u'
  rw [pts, Measure.map_sum hm.aemeasurable, pts]
  congr 1
  funext v
  split_ifs
  · exact Measure.map_dirac' hm _
  · exact Measure.map_zero _

theorem coe_sub_toNNReal (q a : ℝ≥0) : ((q : ℝ≥0∞) - (a : ℝ≥0∞)).toNNReal = q - a := by rw [← ENNReal.coe_sub, ENNReal.toNNReal_coe]

/-- **The block is read from the marks.** -/
theorem coords_block (h : GoodPath x l) {u u' : ℝ≥0} (hu : invR l u ≤ invL l u') (hu' : invL l u' = invR l u') :
    coords (Sk04.block x (invR l u) (invR l u')) = read (pts l u u' fun v => (v, gapMark l x v)) := by
  rw [← hu']
  have hd : dur (pts l u u' fun v => (v, gapMark l x v)) = ((invL l u' - invR l u : ℝ≥0) : ℝ≥0∞) := by
    rw [dur, lintegral_pts]; exact tsum_len h u u'
  have hb : ∀ v, v < u' → before v (pts l u u' fun v => (v, gapMark l x v)) = ((invL l v - invR l u : ℝ≥0) : ℝ≥0∞) := fun v hv => by
    rw [before, lintegral_pts, ← tsum_len h u v]
    refine tsum_congr fun w => ?_
    by_cases h1 : u < (w : ℝ≥0) <;> by_cases h2 : (w : ℝ≥0) < v
    · simp [h1, h2, h2.trans hv, gapMark]
    all_goals simp [h1, h2]
  refine Prod.ext ?_ (funext fun k => ?_)
  · show invL l u' - invR l u = (dur _).toNNReal
    rw [hd, ENNReal.toNNReal_coe]
  set q := TopologicalSpace.denseSeq ℝ≥0 k
  show toC (fun s => x (invR l u + min s (invL l u' - invR l u))) q = (val q _).toReal
  have hx := h.cont
  rw [toC_apply' (by fun_prop), val, lintegral_pts]
  have h1 : invR l u + min q (invL l u' - invR l u) ≤ invL l u' := (add_le_add le_rfl (min_le_right _ _)).trans (add_tsub_cancel_of_le hu).le
  rw [← ENNReal.toReal_ofReal (h.nonneg _), ← tsum_val h (u := u) (u' := u') le_self_add h1]
  congr 1
  refine tsum_congr fun v => ?_
  by_cases hv : u < (v : ℝ≥0) ∧ (v : ℝ≥0) < u'
  · rw [ite_eq_left hv, ite_eq_left hv]
    simp only [hb _ hv.2, coe_sub_toNNReal]
    rw [← piece_fwd h hv q]
    exact congrArg ENNReal.ofReal (toC_apply' (continuous_piece h.cont _ _) _).symm
  · rw [ite_eq_right hv, ite_eq_right hv]

/-- **The reversed block is read, by the same function, from the reflected marks.** -/
theorem coords_blockRev (h : GoodPath x l) {u u' : ℝ≥0} (hu : invR l u ≤ invL l u') (hu' : invL l u' = invR l u') :
    coords (Sk04.blockRev x (invR l u) (invR l u')) = read (pts l u u' fun v => refl u u' (v, gapMark l x v)) := by
  rw [← hu']
  have hd : dur (pts l u u' fun v => refl u u' (v, gapMark l x v)) = ((invL l u' - invR l u : ℝ≥0) : ℝ≥0∞) := by
    rw [dur, lintegral_pts]; exact tsum_len h u u'
  have hb : ∀ v, u < v ∧ v < u' → before (u + u' - v) (pts l u u' fun v => refl u u' (v, gapMark l x v)) =
      ((invL l u' - invR l v : ℝ≥0) : ℝ≥0∞) := fun v hv => by
    rw [before, lintegral_pts, ← tsum_len h v u']
    refine tsum_congr fun w => ?_
    by_cases h2 : (w : ℝ≥0) < u'
    · have h3 : (u + u' - (w : ℝ≥0) < u + u' - v) ↔ v < (w : ℝ≥0) :=
        tsub_lt_tsub_iff_left_of_le (h2.le.trans le_add_self)
      by_cases h1 : v < (w : ℝ≥0)
      · simp [h1, h2, hv.1.trans h1, refl, revMark, gapMark, h3]
      · simp [h1, h2, refl, h3]
    · simp [h2]
  refine Prod.ext ?_ (funext fun k => ?_)
  · show invL l u' - invR l u = (dur _).toNNReal
    rw [hd, ENNReal.toNNReal_coe]
  set q := TopologicalSpace.denseSeq ℝ≥0 k
  show toC (fun s => x (invL l u' - min s (invL l u' - invR l u))) q = (val q _).toReal
  have hx := h.cont
  rw [toC_apply' (by fun_prop), val, lintegral_pts]
  have h1 : invR l u ≤ invL l u' - min q (invL l u' - invR l u) := by
    refine le_trans ?_ (tsub_le_tsub_left (min_le_right _ _) _)
    rw [tsub_tsub_cancel_of_le hu]
  rw [← ENNReal.toReal_ofReal (h.nonneg _), ← tsum_val h (u := u) (u' := u') h1 tsub_le_self]
  congr 1
  refine tsum_congr fun v => ?_
  by_cases hv : u < (v : ℝ≥0) ∧ (v : ℝ≥0) < u'
  · rw [ite_eq_left hv, ite_eq_left hv]
    have e : before (refl u u' ((v : ℝ≥0), gapMark l x v)).1 (pts l u u' fun v => refl u u' (v, gapMark l x v)) = _ := hb _ hv
    rw [e, coe_sub_toNNReal, ← piece_bwd h hv q]
    exact congrArg ENNReal.ofReal (toC_apply' (continuous_piece h.cont _ _) _).symm
  · rw [ite_eq_right hv, ite_eq_right hv]

end MoT.S04B3C
