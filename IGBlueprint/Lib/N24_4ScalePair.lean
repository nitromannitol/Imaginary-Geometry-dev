import IGBlueprint.Lib.N24_4ScaleNorm
import IGBlueprint.Lib.N24_4Crossing

/-! Uniform late-cut decay for the positive parts of two test densities. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P InteractingSLE.FlowDilate

theorem annular_part {f : ℂ → ℝ} (hf : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Function.support (fun z => max (f z) 0) ⊆ ann 0 a b := by
  obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl (0 : ℂ) h0
  obtain ⟨b,hb⟩ := hf.isBounded.subset_ball (0 : ℂ)
  refine ⟨a,max b 1,ha,by positivity,?_⟩
  intro z hz
  have hzf : z ∈ tsupport f := subset_tsupport f (show f z ≠ 0 from fun h =>
    hz (show max (f z) 0 = 0 by simp [h]))
  exact ⟨le_of_not_gt fun h => ha' (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using h)) hzf,
    le_trans (by simpa [dist_eq_norm] using (Metric.mem_ball.mp (hb hzf)).le : ‖z-0‖ ≤ b)
      (le_max_left _ _)⟩

theorem scale_pair {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {f g : ℂ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (h0 : 0 ∉ tsupport f)
    (hg : Continuous g) (hl : HasCompactSupport g) (h0' : 0 ∉ tsupport g)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m : ℕ in atTop, |dualCov (e.outside m) (zeroSpace (e.outside m))
      (testMeasPos f) (testMeasPos (fun z => (r n)⁻¹ ^ 2 * g (aff (r n)⁻¹ 0 z)))| < ε := by
  obtain ⟨a,b,ha,hb,hs⟩ := annular_part hk h0
  obtain ⟨c,d,hc,hd,hu⟩ := annular_part hl h0'
  let v (z : ℂ) := max (g z) 0
  let w (n : ℕ) (z : ℂ) := (r n)⁻¹ ^ 2 * v (aff (r n)⁻¹ 0 z)
  have hv : Continuous v := hg.max continuous_const
  have hv' : HasCompactSupport v := hl.comp_left (g := fun x : ℝ => max x 0) (by simp)
  have hw (n) : Continuous (w n) := continuous_const.mul (hv.comp (continuous_aff _ _))
  have hw' (n) : HasCompactSupport (w n) := by
    have hj : HasCompactSupport (v ∘ aff (r n)⁻¹ 0) :=
      hv'.comp_homeomorph (affHomeo (m := 0) (inv_pos.mpr (hr n)).ne')
    exact HasCompactSupport.mul_left (f := fun _ => (r n)⁻¹ ^ 2) hj
  have hp (n z) : 0 ≤ w n z := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have hbw (n) : (d*r n) * Real.sqrt (∫ z, w n z ^ 2) ≤
      d * Real.sqrt (∫ z, v z ^ 2) + 1 := (scale_size d (hr n) v).le.trans (by linarith)
  have hk' : HasCompactSupport (fun z => max (f z) 0) := hk.comp_left (g := fun x : ℝ => max x 0) (by simp)
  have H := annular_late he ht ha hb (hf.max continuous_const) hk' (fun _ => le_max_right _ _) hs
    (fun n => mul_pos hc (hr n)) (fun n => mul_pos hd (hr n)) (hlim.const_mul_atTop hc)
    hw hw' hp (fun n => scale_support (hr n) hu) (by positivity) hbw hε
  have eq (n : ℕ) : testMeasPos (fun z => (r n)⁻¹ ^ 2 * g (aff (r n)⁻¹ 0 z)) =
      volume.withDensity (fun z => ENNReal.ofReal (w n z)) := by
    unfold testMeasPos
    congr 1
    funext z
    simp only [w,v,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_max,ENNReal.ofReal_zero]
    simp
  have eq' : testMeasPos f = volume.withDensity (fun z => ENNReal.ofReal (max (f z) 0)) := by
    simp [testMeasPos,ENNReal.ofReal_max]
  simp_rw [eq,eq']
  exact H

end IGBlueprint.Lib.N24_4
