import IGBlueprint.Lib.N29_4ForceCoordinates
import IGBlueprint.Lib.N29_4PlaneVariation

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem forcePosition_variation_at {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    (e : ℝ) {T : ℝ≥0} {R : ℝ} {z : ℂ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R)
    (hr : 64*R < z.im) :
    PartitionVariationBound (fun t => forcePosition a w e t z) T
      (R/2+((absTotal w .left+absTotal w .right)*wordRadius w R)+|e| *(12*R)) := by
  have hL := moment_variation ha hw .left hR hK htrack
  have hRt := moment_variation ha hw .right hR hK htrack
  have h1 := (hL.add hRt).smul (1/2:ℝ)
  have h2 := (((edge_variation ha hR hK htrack .right).sub
    (edge_variation ha hR hK htrack .left)).smul e).smul (1/2:ℝ)
  have h := (high_map_variation_at ha hR hK hr).add (ofReal_variation (h1.add h2))
  unfold forcePosition
  convert h using 1
  · funext t
    simp only [smul_eq_mul]
    push_cast
    ring
  · rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring


theorem weightedArgs_variation_at {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    (s : Side) {T : ℝ≥0} {R : ℝ} {z : ℂ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R)
    (hr : 64*R+8*wordRadius w R+2 < z.im) :
    PartitionVariationBound (fun t => a.weightedArgs w s t (a.g t z)) T
      (absTotal w s*((4/z.im)*(R/2+2*wordRadius w R))) := by
  let B := wordRadius w R
  let l := w.atSide s
  have h (i : Fin l.length) : PartitionVariationBound
      (fun t => (a.g t z-a.mark s (l.get i).1 t).arg) T ((4/z.im)*(R/2+2*B)) := by
    have hx : 0 ≤ s.sign*(l.get i).1 := by
      cases s
      · simpa [l,Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
      · simpa [l,Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i
    have hv (t : ℝ≥0) (ht : t ≤ T) : |a.mark s (l.get i).1 t| ≤ B :=
      wordRadius_mark ha t hw hR
        ((fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK)
        ((image_mono (Icc_subset_Icc_right ht)).trans htrack) s i
    have hm := (((n29_3 a ha).2.2.2.2.2.1 s).2.2.2 (l.get i).1 hx)
    exact high_moving_arg_variation_at ha hR hK hv (signed_mono_variation (s := s) hm.2.2 (hv 0 zero_le) (hv T le_rfl)) hr
  have hsum := PartitionVariationBound.sum (s := (univ : Finset (Fin l.length)))
    (f := fun i t => (l.get i).2*(a.g t z-a.mark s (l.get i).1 t).arg)
    (C := fun i => |(l.get i).2| *((4/z.im)*(R/2+2*B))) (fun i _ => (h i).smul (l.get i).2)
  apply hsum.mono
  rw [←sum_mul,absTotal]


theorem forceBase_variation_at {a : HalfPath} (ha : a.valid) (q : ℝ) {w : Word} (hw : w.legal)
    (b e : ℝ) {T : ℝ≥0} {R : ℝ} {z : ℂ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R)
    (hr : 64*R+8*wordRadius w R+2 < z.im) :
    PartitionVariationBound (fun t => forceBase a q w b e t z) T
      (|(Real.sqrt q)⁻¹| *(absTotal w .left+absTotal w .right+2*|e|)*
        ((4/z.im)*(R/2+2*wordRadius w R))+|chi q| *(4*(R/z.im))) := by
  let B := wordRadius w R
  have hB : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  have hr0 : 0 < z.im := by linarith
  have hR' := wordRadius_ge w R
  have h_arg (s : Side) : PartitionVariationBound (fun t => (a.g t z-a.edge s t).arg) T
      ((4/z.im)*(R/2+2*B)) := by
    apply high_moving_arg_variation_at ha hR hK (v := a.edge s) ?_ ?_ hr
    · intro t ht
      exact (edge_bound ha t hR ((fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK)
        ((image_mono (Icc_subset_Icc_right ht)).trans htrack) s).trans hR'
    · exact (edge_variation ha hR hK htrack s).mono (by linarith)
  have h1 := weightedArgs_variation_at ha hw .left hR hK htrack hr
  have h2 := weightedArgs_variation_at ha hw .right hR hK htrack hr
  have h3 := ((h_arg .right).sub (h_arg .left)).smul e
  have h4 := high_deriv_arg_variation_at ha hR hK (show 64*R < z.im by linarith)
  have h := ((PartitionVariationBound.const (T := T) b).sub (((h1.add h2).add h3).smul (Real.sqrt q)⁻¹)).sub
    (h4.smul (chi q))
  unfold forceBase
  convert h using 1
  · funext t
    simp [smul_eq_mul]
  · ring


end IGBlueprint.Lib.N29_4
