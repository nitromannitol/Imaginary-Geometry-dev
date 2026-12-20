import IGBlueprint.Lib.N29_4HighStateVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The complex BV coordinate obtained by collecting the current force
marks in the first sine coefficient. -/
def forcePosition (a : HalfPath) (w : Word) (e : ℝ) (t : ℝ≥0) (z : ℂ) : ℂ :=
  a.g t z+(((moment a w .left t+moment a w .right t)/2+e*(a.edge .right t-a.edge .left t)/2 : ℝ):ℂ)

/-- The remaining real finite-variation part of the force mean. -/
def forceBase (a : HalfPath) (q : ℝ) (w : Word) (b e : ℝ) (t : ℝ≥0) (z : ℂ) : ℝ :=
  b-(Real.sqrt q)⁻¹*
    (a.weightedArgs w .left t (a.g t z)+a.weightedArgs w .right t (a.g t z)+
      e*((a.g t z-a.edge .right t).arg-(a.g t z-a.edge .left t).arg))-chi q*a.argDeriv t z

/-- The actual force-mean representation with the normalized first sine
moment U as its only martingale coordinate. -/
theorem forcePosition_add_first {a : HalfPath} {q : ℝ} (hq : 0 < q) (w : Word)
    (t : ℝ≥0) (W e : ℝ) (z : ℂ) :
    forcePosition a w e t z+(((Real.sqrt q/2)*(-(Real.sqrt q)⁻¹*(2*readA a w t W e)) : ℝ):ℂ) =
      a.g t z-(W : ℂ) := by
  unfold forcePosition readA
  push_cast
  field_simp [Real.sqrt_pos.2 hq |>.ne']
  ring

theorem forceMean_eq_forceCoordinates {a : HalfPath} {q : ℝ} (hq : 0 < q) (w : Word)
    (b : ℝ) (t : ℝ≥0) (W e : ℝ) (z : ℂ) :
    a.forceMean q w b t W e z =
      forceBase a q w b e t z- (2*(Real.sqrt q)⁻¹)*
        (forcePosition a w e t z+(((Real.sqrt q/2)*(-(Real.sqrt q)⁻¹*(2*readA a w t W e)) : ℝ):ℂ)).arg := by
  rw [forcePosition_add_first hq]
  unfold HalfPath.forceMean forceBase
  ring

/-- Quantitative variation of the weighted sum of actual geometric mark
images on a bounded physical prefix. -/
theorem moment_variation {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    (s : Side) {T : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R) :
    PartitionVariationBound (fun t => moment a w s t) T (2*wordRadius w R*absTotal w s) := by
  let B := wordRadius w R
  have hB : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  let l := w.atSide s
  have h (i : Fin l.length) : PartitionVariationBound (a.mark s (l.get i).1) T (2*B) := by
    have hx : 0 ≤ s.sign*(l.get i).1 := by
      cases s
      · simpa [l,Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
      · simpa [l,Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i
    have hm := (((n29_3 a ha).2.2.2.2.2.1 s).2.2.2 (l.get i).1 hx)
    have h0 : |a.mark s (l.get i).1 0| ≤ B :=
      wordRadius_mark ha 0 hw hR
        ((fillH_mono (image_mono (Icc_subset_Icc_right (zero_le (a := T))))).trans hK)
        ((image_mono (Icc_subset_Icc_right (zero_le (a := T)))).trans htrack) s i
    exact signed_mono_variation (s := s) hm.2.2 h0 (wordRadius_mark ha T hw hR hK htrack s i)
  have hsum := PartitionVariationBound.sum (s := (univ : Finset (Fin l.length)))
    (f := fun i t => (l.get i).2*a.mark s (l.get i).1 t)
    (C := fun i => |(l.get i).2| *(2*B)) (fun i _ => (h i).smul (l.get i).2)
  apply hsum.mono
  rw [←sum_mul,absTotal]
  dsimp [B,l]
  ring_nf
  exact le_rfl

/-- The complete complex coordinate P has bounded variation with a
deterministic bound depending only on the physical radius and word. -/
theorem forcePosition_variation {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    (e : ℝ) {T : ℝ≥0} {R r : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R)
    (hr : 64*R < r) :
    PartitionVariationBound (fun t => forcePosition a w e t (r*I)) T
      (R/2+((absTotal w .left+absTotal w .right)*wordRadius w R)+|e| *(12*R)) := by
  have hL := moment_variation ha hw .left hR hK htrack
  have hRt := moment_variation ha hw .right hR hK htrack
  have h1 := (hL.add hRt).smul (1/2:ℝ)
  have h2 := (((edge_variation ha hR hK htrack .right).sub
    (edge_variation ha hR hK htrack .left)).smul e).smul (1/2:ℝ)
  have h := (high_map_variation ha hR hK hr).add (ofReal_variation (h1.add h2))
  unfold forcePosition
  convert h using 1
  · funext t
    simp only [smul_eq_mul]
    push_cast
    ring
  · rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring

/-- The actual weighted argument sum has a deterministic variation
bound at sufficiently remote points. -/
theorem weightedArgs_variation {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    (s : Side) {T : ℝ≥0} {R r : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R)
    (hr : 64*R+8*wordRadius w R+2 < r) :
    PartitionVariationBound (fun t => a.weightedArgs w s t (a.g t (r*I))) T
      (absTotal w s*((4/r)*(R/2+2*wordRadius w R))) := by
  let B := wordRadius w R
  let l := w.atSide s
  have h (i : Fin l.length) : PartitionVariationBound
      (fun t => (a.g t (r*I)-a.mark s (l.get i).1 t).arg) T ((4/r)*(R/2+2*B)) := by
    have hx : 0 ≤ s.sign*(l.get i).1 := by
      cases s
      · simpa [l,Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
      · simpa [l,Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i
    have hv (t : ℝ≥0) (ht : t ≤ T) : |a.mark s (l.get i).1 t| ≤ B :=
      wordRadius_mark ha t hw hR
        ((fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK)
        ((image_mono (Icc_subset_Icc_right ht)).trans htrack) s i
    have hm := (((n29_3 a ha).2.2.2.2.2.1 s).2.2.2 (l.get i).1 hx)
    exact high_moving_arg_variation ha hR hK hv (signed_mono_variation (s := s) hm.2.2 (hv 0 zero_le) (hv T le_rfl)) hr
  have hsum := PartitionVariationBound.sum (s := (univ : Finset (Fin l.length)))
    (f := fun i t => (l.get i).2*(a.g t (r*I)-a.mark s (l.get i).1 t).arg)
    (C := fun i => |(l.get i).2| *((4/r)*(R/2+2*B))) (fun i _ => (h i).smul (l.get i).2)
  apply hsum.mono
  rw [←sum_mul,absTotal]

/-- The remaining real term of the force mean has a deterministic
variation bound on the bounded prefix. -/
theorem forceBase_variation {a : HalfPath} (ha : a.valid) (q : ℝ) {w : Word} (hw : w.legal)
    (b e : ℝ) {T : ℝ≥0} {R r : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R)
    (hr : 64*R+8*wordRadius w R+2 < r) :
    PartitionVariationBound (fun t => forceBase a q w b e t (r*I)) T
      (|(Real.sqrt q)⁻¹| *(absTotal w .left+absTotal w .right+2*|e|)*
        ((4/r)*(R/2+2*wordRadius w R))+|chi q| *(4*(R/r))) := by
  let B := wordRadius w R
  have hB : 0 ≤ B := (by positivity : 0 ≤ 6*R).trans (wordRadius_ge w R)
  have hr0 : 0 < r := by linarith
  have hR' := wordRadius_ge w R
  have h_arg (s : Side) : PartitionVariationBound (fun t => (a.g t (r*I)-a.edge s t).arg) T
      ((4/r)*(R/2+2*B)) := by
    apply high_moving_arg_variation ha hR hK (v := a.edge s) ?_ ?_ hr
    · intro t ht
      exact (edge_bound ha t hR ((fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK)
        ((image_mono (Icc_subset_Icc_right ht)).trans htrack) s).trans hR'
    · exact (edge_variation ha hR hK htrack s).mono (by linarith)
  have h1 := weightedArgs_variation ha hw .left hR hK htrack hr
  have h2 := weightedArgs_variation ha hw .right hR hK htrack hr
  have h3 := ((h_arg .right).sub (h_arg .left)).smul e
  have h4 := high_deriv_arg_variation ha hR hK (show 64*R < r by linarith)
  have h := ((PartitionVariationBound.const (T := T) b).sub (((h1.add h2).add h3).smul (Real.sqrt q)⁻¹)).sub
    (h4.smul (chi q))
  unfold forceBase
  convert h using 1
  · funext t
    simp [smul_eq_mul]
  · ring

end IGBlueprint.Lib.N29_4
