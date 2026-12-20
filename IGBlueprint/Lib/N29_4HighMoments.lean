import IGBlueprint.Lib.N29_4ShiftRead
import IGBlueprint.Lib.N29_4GreenDiagonal

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal ComplexConjugate

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The high-point force mean is continuous on a bounded prefix window
for any continuous driver and a constant height shift. -/
theorem high_force_time_continuous {a : HalfPath} (ha : a.valid) (q : ℝ) {w : Word} (hw : w.legal)
    (b e : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < r) :
    ContinuousOn (fun t => a.forceMean q w b t (W t) e (r*I)) (Iic T) := by
  have harg := high_mark_arg_continuous ha hR hK hr hW.continuousOn
  have hA := (high_weightedArgs_continuous ha hR hK hr hw .left).add
    (high_weightedArgs_continuous ha hR hK hr hw .right)
  have hB := (high_mark_arg_continuous ha hR hK hr (edge_continuous ha .right).continuousOn).sub
    (high_mark_arg_continuous ha hR hK hr (edge_continuous ha .left).continuousOn)
  have hD := (high_read_continuous ha hR hK hr).2
  unfold HalfPath.forceMean
  exact (continuousOn_const.sub (continuousOn_const.mul
    (((continuousOn_const.mul harg).add hA).add (continuousOn_const.mul hB)))).sub (continuousOn_const.mul hD)

/-- The regular Green read between two high points, including the diagonal,
is continuous throughout every bounded prefix window. -/
theorem highGreenDiff_continuous {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r s : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R)
    (hr : 8*R+2 < r) (hs : 8*R+2 < s) :
    ContinuousOn (fun t => actualGreenDiff a t (r*I) (s*I)) (Iic T) := by
  let z := (r : ℂ)*I
  let y := (s : ℂ)*I
  have hz (t : ℝ≥0) (ht : t ≤ T) : z ∈ a.exterior t := highBump_survives ha hR hK hr ht (mem_closedBall_self zero_le_one)
  have hy (t : ℝ≥0) (ht : t ≤ T) : y ∈ a.exterior t := highBump_survives ha hR hK hs ht (mem_closedBall_self zero_le_one)
  have hg := (high_read_continuous ha hR hK (show 8*R < r by linarith)).1
  have hh := (high_read_continuous ha hR hK (show 8*R < s by linarith)).1
  have hz' (t : ℝ≥0) (ht : t ≤ T) : z ∈ QuantumZipper.H \ fillH (a.track t) := by
    change z ∈ H \ fillH (a.track t)
    rw [←exterior_eq_fill ha]
    exact hz t ht
  have hy' (t : ℝ≥0) (ht : t ≤ T) : y ∈ QuantumZipper.H \ fillH (a.track t) := by
    change y ∈ H \ fillH (a.track t)
    rw [←exterior_eq_fill ha]
    exact hy t ht
  have hgH (t : ℝ≥0) (ht : t ≤ T) : 0 < (a.g t z).im :=
    (actual_mapOut ha t).1.2.mapsTo (hz' t ht)
  have hhH (t : ℝ≥0) (ht : t ≤ T) : 0 < (a.g t y).im :=
    (actual_mapOut ha t).1.2.mapsTo (hy' t ht)
  by_cases he : z = y
  · have hd := surviving_deriv_continuous ha (hz T le_rfl)
    have hn (t : ℝ≥0) (ht : t ∈ Iic T) : deriv (a.g t) z ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn (prefix_hull ha t).isOpen (actual_mapOut ha t).1.1
        (actual_mapOut ha t).1.2.injOn (hz' t ht)
    have h1 : ContinuousOn (fun t => Real.log (a.g t z).im) (Iic T) :=
      Real.continuousOn_log.comp (continuous_im.comp_continuousOn hg) (fun t ht => (hgH t ht).ne')
    have h2 : ContinuousOn (fun t => Real.log ‖deriv (a.g t) z‖) (Iic T) :=
      Real.continuousOn_log.comp hd.norm (fun t ht => norm_ne_zero_iff.2 (hn t ht))
    refine (((continuousOn_const : ContinuousOn (fun _ : ℝ≥0 => Real.log z.im) (Iic T)).sub h1).add h2).congr fun t ht => ?_
    change actualGreenDiff a t z y = _
    rw [←he,actualGreenDiff_diagonal ha t (hz t ht)]
    rfl
  · have hn (t : ℝ≥0) (ht : t ∈ Iic T) : a.g t z-a.g t y ≠ 0 := sub_ne_zero.2
      (fun h => he ((actual_mapOut ha t).1.2.injOn (hz' t ht)
        (hy' t ht) h))
    have hn' (t : ℝ≥0) (ht : t ∈ Iic T) : a.g t z-conj (a.g t y) ≠ 0 := by
      intro h
      have h' := congrArg im h
      rw [sub_im,conj_im,zero_im] at h'
      linarith [hgH t ht,hhH t ht]
    have h1 : ContinuousOn (fun t => Real.log ‖a.g t z-conj (a.g t y)‖) (Iic T) :=
      Real.continuousOn_log.comp (hg.sub (continuous_conj.comp_continuousOn hh)).norm
        (fun t ht => norm_ne_zero_iff.2 (hn' t ht))
    have h2 : ContinuousOn (fun t => Real.log ‖a.g t z-a.g t y‖) (Iic T) :=
      Real.continuousOn_log.comp (hg.sub hh).norm (fun t ht => norm_ne_zero_iff.2 (hn t ht))
    refine ((continuousOn_const : ContinuousOn (fun _ : ℝ≥0 => QuantumZipper.greenH z y) (Iic T)).sub (h1.sub h2)).congr fun t ht => ?_
    exact actualGreenDiff_eq ha t (hz t ht) (hy t ht) he

end IGBlueprint.Lib.N29_4
